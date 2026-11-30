-- Prove2me | Definitions.hex_91.hex_4e.Def_HCLS_B2
-- name    : HCLS_B2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:28:19.077054+00:00
-- url     : https://prove2.me/theorems/914e17a6-446b-54ae-ad01-a1e2833e8ecd
-- title:
--   HCLS library B2: leaf invariants and cost composition
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): rules for properties of all finished leaves of structured programs, monotonicity of expectations under leaf properties, composition of expected cost bounds, and preservation of label-size bounds.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_ef.hex_67.Def_HCLS_A2
import Definitions.hex_54.hex_df.Def_HCLS_B1

section
namespace HCLS
open HardCoreLocalSampling.Local

variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem AllDone_imp {P Q : Config → Prop} {T : CT Res} (h : AllDone P T)
    (hPQ : ∀ c, P c → Q c) : AllDone Q T := by
  unfold AllDone at *
  exact rules_All_imp _ h (fun r hr => by cases r <;> simp_all)

theorem AllDone_and {P Q : Config → Prop} {T : CT Res} (h1 : AllDone P T) (h2 : AllDone Q T) :
    AllDone (fun c => P c ∧ Q c) T := by
  unfold AllDone at *
  induction T with
  | leaf r => cases r <;> simp_all [CT.All]
  | node t e iht ihe => exact ⟨iht h1.1 h2.1, ihe h1.2 h2.2⟩

theorem AllDone_of_DExec {S : Stmt} {c c' : Config} (h : DExec O ξ S c c') (n : ℕ) :
    AllDone (fun x => x = c') (sem O ξ S n c) := by
  rcases rules_dexec_shape h n with e | ⟨x, e, -, -⟩
  · rw [e]; show c' = c'; rfl
  · rw [e]; trivial

theorem AllDone_skip (Q : Config → Prop) (n : ℕ) (c : Config) (h : Q c) :
    AllDone Q (sem O ξ .skip n c) := by
  rw [sem.eq_1]; exact h

theorem AllDone_ins (Q : Config → Prop) (i : Instr) (hi : ∀ d, i ≠ .flip d) (n : ℕ) (c : Config)
    (h : Q (exec O (fun _ => false) ξ c i)) : AllDone Q (sem O ξ (.ins i) n c) := by
  rw [sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd)]; exact h

theorem AllDone_flip (Q : Config → Prop) (d n : ℕ) (c : Config)
    (h : ∀ b, Q (exec O (fun _ => b) ξ c (.flip d))) : AllDone Q (sem O ξ (.ins (.flip d)) n c) := by
  rw [sem.eq_2]; exact ⟨h true, h false⟩

theorem AllDone_seq (P Q : Config → Prop) (s t : Stmt) (n : ℕ) (c : Config)
    (h1 : AllDone P (sem O ξ s n c)) (h2 : ∀ c', P c' → AllDone Q (sem O ξ t n c')) :
    AllDone Q (sem O ξ (.seq s t) n c) := by
  rw [sem.eq_4]
  unfold AllDone at *
  refine rules_All_bind _ _ h1 ?_
  intro r hr
  cases r with
  | done c' => exact h2 c' hr
  | part c' => trivial

theorem AllDone_ite (Q : Config → Prop) (C : Cond) (s t : Stmt) (n : ℕ) (c : Config)
    (h1 : C.holds c = true → AllDone Q (sem O ξ s n (C.after c)))
    (h2 : C.holds c = false → AllDone (fun x => Q (jmpC x)) (sem O ξ t n (C.after c))) :
    AllDone Q (sem O ξ (.ite C s t) n c) := by
  rw [sem.eq_5]
  split_ifs with hc
  · exact h1 hc
  · have h2' := h2 (by simpa using hc)
    unfold AllDone at *
    refine rules_All_bind _ _ h2' ?_
    intro r hr
    cases r with
    | done c' => exact hr
    | part c' => trivial

theorem AllDone_nbr (Q : Config → Prop) (d x i : ℕ) (s t : Stmt) (n : ℕ) (c : Config)
    (h1 : ∀ u, O.neighbor (c.L x) (c.A i) = some u →
      AllDone (fun y => Q (jmpC y)) (sem O ξ s n (nbrSome d x i u c)))
    (h2 : O.neighbor (c.L x) (c.A i) = none → AllDone Q (sem O ξ t n (nbrNone x i c))) :
    AllDone Q (sem O ξ (.nbr d x i s t) n c) := by
  rw [sem.eq_8]
  split
  · rename_i u hu
    have h1' := h1 u hu
    unfold AllDone at *
    refine rules_All_bind _ _ h1' ?_
    intro r hr
    cases r with
    | done c' => exact hr
    | part c' => trivial
  · rename_i hu
    exact h2 hu

theorem AllDone_loop (Inv Q : Config → Prop) (C : Cond) (s : Stmt)
    (hbody : ∀ c, Inv c → C.holds c = true → ∀ m,
      AllDone (fun x => Inv (jmpC x)) (sem O ξ s m (C.after c)))
    (hexit : ∀ c, Inv c → C.holds c = false → Q (jmpC (C.after c))) :
    ∀ n c, Inv c → AllDone Q (sem O ξ (.loop C s) n c) := by
  intro n
  induction n with
  | zero => intro c _; rw [sem.eq_6]; trivial
  | succ m ih =>
    intro c hc
    rw [sem.eq_7]
    split_ifs with hC
    · have hb := hbody c hc hC (m + 1)
      unfold AllDone at *
      refine rules_All_bind _ _ hb ?_
      intro r hr
      cases r with
      | done c' => exact ih _ hr
      | part c' => trivial
    · exact hexit c hc (by simpa using hC)

theorem E_mono_all {P : Config → Prop} (S : Stmt) (n : ℕ) (c : Config)
    (h : AllDone P (sem O ξ S n c)) {f f' g g' : Config → ENNReal}
    (hf : ∀ x, P x → f x ≤ f' x) (hg : ∀ x, g x ≤ g' x) :
    E O ξ S n f g c ≤ E O ξ S n f' g' c := by
  rw [rules_E_def, rules_E_def]
  unfold AllDone at h
  exact rules_expect_mono_all _ h (fun r hr => by
    cases r with
    | done x => exact hf x hr
    | part x => exact hg x)

theorem Ep_mono_all {P : Config → Prop} (S : Stmt) (c : Config)
    (h : ∀ n, AllDone P (sem O ξ S n c)) {f f' : Config → ENNReal}
    (hf : ∀ x, P x → f x ≤ f' x) : Ep O ξ S f c ≤ Ep O ξ S f' c := by
  unfold Ep
  exact iSup_mono fun n => E_mono_all S n c (h n) hf (fun _ => le_rfl)

theorem E_word_ge (S : Stmt) (n : ℕ) (c : Config) :
    (c.word : ENNReal) ≤ E O ξ S n (fun x => (x.word : ENNReal)) (fun x => (x.word : ENNReal)) c := by
  rw [← E_const (O := O) (ξ := ξ) S n (c.word : ENNReal) c, rules_E_def, rules_E_def]
  exact rules_expect_mono_all _ (rules_sem_word n S c) (fun r hr => by
    cases r with
    | done x => simp only [rulesF, rulesW] at hr ⊢; exact_mod_cast hr
    | part x => simp only [rulesF, rulesW] at hr ⊢; exact_mod_cast (by omega : c.word ≤ x.word))

theorem E_bit_ge (S : Stmt) (n : ℕ) (c : Config) :
    (c.bit : ENNReal) ≤ E O ξ S n (fun x => (x.bit : ENNReal)) (fun x => (x.bit : ENNReal)) c := by
  rw [← E_const (O := O) (ξ := ξ) S n (c.bit : ENNReal) c, rules_E_def, rules_E_def]
  exact rules_expect_mono_all _ (sem_costs O ξ S n c) (fun r hr => by
    cases r with
    | done x => simp only [rulesF] at hr ⊢; exact_mod_cast hr.2
    | part x => simp only [rulesF] at hr ⊢; exact_mod_cast (by omega : c.bit ≤ x.bit))

theorem E_dexec_seq {s t : Stmt} {c c₁ : Config} (h : DExec O ξ s c c₁) (n : ℕ)
    (f g : Config → ENNReal)
    (hg : ∀ x, x.word ≤ c₁.word → x.bit ≤ c₁.bit → g x ≤ E O ξ t n f g c₁) :
    E O ξ (.seq s t) n f g c ≤ E O ξ t n f g c₁ := by
  rw [E_seq]
  exact DExec.E_le h n _ g hg

theorem Ep_dexec_seq {s t : Stmt} {c c₁ : Config} (h : DExec O ξ s c c₁) (f : Config → ENNReal) :
    Ep O ξ (.seq s t) f c = Ep O ξ t f c₁ := by
  rw [Ep_seq, DExec.Ep_eq h]

theorem CostBound_of_DExec {S : Stmt} {c c' : Config} (h : DExec O noExt S c c') {Kw Kb : ℕ}
    (hc : DCost c c' Kw Kb) : CostBound O S c Kw Kb := by
  intro n
  have hc' := h.costs
  constructor
  · refine (DExec.E_le h n _ _ (fun x hx _ => by exact_mod_cast hx)).trans ?_
    exact_mod_cast hc.1
  · refine (DExec.E_le h n _ _ (fun x _ hx => by exact_mod_cast hx)).trans ?_
    exact_mod_cast hc.2

theorem CostBound_seq {P : Config → Prop} (s t : Stmt) (c : Config) (Ks Kt Ks' Kt' : ℕ)
    (hP : ∀ n, AllDone P (sem O noExt s n c)) (hs : CostBound O s c Ks Ks')
    (ht : ∀ c', P c' → CostBound O t c' Kt Kt') :
    CostBound O (.seq s t) c (Ks + Kt) (Ks' + Kt') := by
  intro n
  constructor
  · rw [E_seq]
    calc E O noExt s n (fun c' => E O noExt t n (fun x => (x.word : ENNReal))
            (fun x => (x.word : ENNReal)) c') (fun x => (x.word : ENNReal)) c
        ≤ E O noExt s n (fun x => (x.word : ENNReal) + (Kt : ENNReal))
            (fun x => (x.word : ENNReal) + (Kt : ENNReal)) c := by
          refine E_mono_all s n c (hP n) (fun x hx => ?_) (fun x => le_self_add)
          have := ((ht x hx) n).1
          push_cast at this; exact this
      _ = E O noExt s n (fun x => (x.word : ENNReal)) (fun x => (x.word : ENNReal)) c + Kt := by
          rw [E_add, E_const]
      _ ≤ ((c.word + Ks : ℕ) : ENNReal) + Kt := by gcongr; exact (hs n).1
      _ = ((c.word + (Ks + Kt) : ℕ) : ENNReal) := by push_cast; ring
  · rw [E_seq]
    calc E O noExt s n (fun c' => E O noExt t n (fun x => (x.bit : ENNReal))
            (fun x => (x.bit : ENNReal)) c') (fun x => (x.bit : ENNReal)) c
        ≤ E O noExt s n (fun x => (x.bit : ENNReal) + (Kt' : ENNReal))
            (fun x => (x.bit : ENNReal) + (Kt' : ENNReal)) c := by
          refine E_mono_all s n c (hP n) (fun x hx => ?_) (fun x => le_self_add)
          have := ((ht x hx) n).2
          push_cast at this; exact this
      _ = E O noExt s n (fun x => (x.bit : ENNReal)) (fun x => (x.bit : ENNReal)) c + Kt' := by
          rw [E_add, E_const]
      _ ≤ ((c.bit + Ks' : ℕ) : ENNReal) + Kt' := by gcongr; exact (hs n).2
      _ = ((c.bit + (Ks' + Kt') : ℕ) : ENNReal) := by push_cast; ring

theorem r2_upd_le {lb d v : ℕ} {f : ℕ → ℕ} (hf : ∀ i, Nat.size (f i) ≤ lb)
    (hv : Nat.size v ≤ lb) : ∀ i, Nat.size (Function.update f d v i) ≤ lb := by
  intro i; rw [Function.update_apply]; split_ifs
  · exact hv
  · exact hf i

theorem r2_lab_exec {Δ lb : ℕ} (hO : OracleOK O Δ lb) (ω : ℕ → Bool) (c : Config) (i : Instr)
    (hc : LabOK lb c) : LabOK lb (exec O ω ξ c i) := by
  obtain ⟨h1, h2⟩ := hc
  cases i with
  | lcopy d s => exact ⟨r2_upd_le h1 (h1 s), h2⟩
  | lload d a => exact ⟨r2_upd_le h1 (h2 _), h2⟩
  | lstore a s => exact ⟨h1, r2_upd_le h2 (h1 s)⟩
  | neighbor d x i tgt =>
    simp only [exec]
    split
    · rename_i u hu
      exact ⟨r2_upd_le h1 (hO.2.2.1 _ _ _ hu), h2⟩
    · exact ⟨h1, h2⟩
  | ljeq x y t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | ljlt x y t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | ajz x t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | ajeq x y t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | ajlt x y t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | njz x t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | njlt x y t => simp only [exec, Config.branch]; split_ifs <;> exact ⟨h1, h2⟩
  | _ => exact ⟨h1, h2⟩

theorem r2_lab_after {lb : ℕ} (C : Cond) (c : Config) (hc : LabOK lb c) : LabOK lb (C.after c) := hc

theorem r2_lab_jmp {lb : ℕ} (c : Config) (hc : LabOK lb c) : LabOK lb (jmpC c) := hc

theorem r2_lab_some {Δ lb : ℕ} (hO : OracleOK O Δ lb) {d x i u : ℕ} {c : Config}
    (hu : O.neighbor (c.L x) (c.A i) = some u) (hc : LabOK lb c) : LabOK lb (nbrSome d x i u c) :=
  ⟨r2_upd_le hc.1 (hO.2.2.1 _ _ _ hu), hc.2⟩

theorem r2_lab_none {lb : ℕ} (x i : ℕ) (c : Config) (hc : LabOK lb c) : LabOK lb (nbrNone x i c) := hc

theorem r2_sem_inv (Inv : Config → Prop)
    (hexec : ∀ c ω i, Inv c → Inv (exec O ω ξ c i))
    (hafter : ∀ C c, Inv c → Inv (Cond.after C c)) (hjmp : ∀ c, Inv c → Inv (jmpC c))
    (hsome : ∀ d x i u c, O.neighbor (c.L x) (c.A i) = some u → Inv c → Inv (nbrSome d x i u c))
    (hnone : ∀ x i c, Inv c → Inv (nbrNone x i c)) :
    ∀ n S c, Inv c → (sem O ξ S n c).All (fun r => Inv r.cfg) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro S
  induction S with
  | skip => intro c hc; rw [sem.eq_1]; exact hc
  | ins i =>
    intro c hc
    by_cases hf : ∃ d, i = .flip d
    · obtain ⟨d, rfl⟩ := hf
      rw [sem.eq_2]; exact ⟨hexec c (fun _ => true) (.flip d) hc, hexec c (fun _ => false) (.flip d) hc⟩
    · push Not at hf
      rw [sem.eq_3 _ _ _ _ _ (fun d hd => hf d hd)]; exact hexec c (fun _ => false) i hc
  | seq s t ihs iht =>
    intro c hc
    rw [sem.eq_4]
    refine rules_All_bind _ _ (ihs c hc) ?_
    intro r hr
    cases r with
    | done c' => exact iht c' hr
    | part c' => exact hr
  | ite C s t ihs iht =>
    intro c hc
    rw [sem.eq_5]
    split_ifs
    · exact ihs _ (hafter _ _ hc)
    · refine rules_All_bind _ _ (iht _ (hafter _ _ hc)) ?_
      intro r hr
      cases r with
      | done c' => exact hjmp _ hr
      | part c' => exact hr
  | loop C s ihs =>
    intro c hc
    cases n with
    | zero => rw [sem.eq_6]; exact hc
    | succ m =>
      rw [sem.eq_7]
      split_ifs
      · refine rules_All_bind _ _ (ihs _ (hafter _ _ hc)) ?_
        intro r hr
        cases r with
        | done c' => exact ihn m (Nat.lt_succ_self m) _ _ (hjmp _ hr)
        | part c' => exact hr
      · exact hjmp _ (hafter _ _ hc)
  | nbr d x i s t ihs iht =>
    intro c hc
    rw [sem.eq_8]
    split
    · rename_i u hu
      refine rules_All_bind _ _ (ihs _ (hsome _ _ _ _ _ hu hc)) ?_
      intro r hr
      cases r with
      | done c' => exact hjmp _ hr
      | part c' => exact hr
    · exact iht _ (hnone _ _ _ hc)

theorem LabOK_DExec {Δ lb : ℕ} (hO : OracleOK O Δ lb) {S : Stmt} {c c' : Config}
    (h : DExec O ξ S c c') (hc : LabOK lb c) : LabOK lb c' := by
  induction h with
  | skip c => exact hc
  | ins i c hi => exact r2_lab_exec hO _ c i hc
  | seq s t c c₁ c₂ _ _ ih1 ih2 => exact ih2 (ih1 hc)
  | iteT C s t c c' _ _ ih => exact ih (r2_lab_after C c hc)
  | iteF C s t c c' _ _ ih => exact r2_lab_jmp _ (ih (r2_lab_after C c hc))
  | loopT C s c c₁ c₂ _ _ _ ih1 ih2 => exact ih2 (r2_lab_jmp _ (ih1 (r2_lab_after C c hc)))
  | loopF C s c _ => exact r2_lab_jmp _ (r2_lab_after C c hc)
  | nbrS d x i s t c c' u hu _ ih => exact r2_lab_jmp _ (ih (r2_lab_some hO hu hc))
  | nbrN d x i s t c c' _ _ ih => exact ih (r2_lab_none x i c hc)

theorem LabOK_sem {Δ lb : ℕ} (hO : OracleOK O Δ lb) (S : Stmt) (n : ℕ) (c : Config)
    (hc : LabOK lb c) : (sem O ξ S n c).All (fun r => LabOK lb r.cfg) := by
  exact r2_sem_inv (LabOK lb) (fun c ω i h => r2_lab_exec hO ω c i h)
    (fun C c h => r2_lab_after C c h) (fun c h => r2_lab_jmp c h)
    (fun d x i u c hu h => r2_lab_some hO hu h) (fun x i c h => r2_lab_none x i c h) n S c hc

theorem Insens_mono {bs bs' outs outs' : List ℕ} {lo lo' : ℕ} {f : Config → ENNReal}
    (h : Insens bs' outs' lo' f) (hbs : ∀ b ∈ bs, b ∈ bs')
    (houts : ∀ i ∈ outs', i ∈ outs ∨ i / 100 ∉ bs) (hlo : lo' ≤ lo) : Insens bs outs lo f := by
  intro c₁ c₂ hA
  apply h
  obtain ⟨hN, hL, hM⟩ := hA
  refine ⟨fun i hi => ?_, fun i hi => hL i (fun hb => hi (hbs _ hb)), fun a ha => hM a (by omega)⟩
  rcases hi with hi | hi
  · exact hN i (Or.inl (fun hb => hi (hbs _ hb)))
  · rcases houts i hi with h' | h'
    · exact hN i (Or.inr h')
    · exact hN i (Or.inl h')

end HCLS

end


