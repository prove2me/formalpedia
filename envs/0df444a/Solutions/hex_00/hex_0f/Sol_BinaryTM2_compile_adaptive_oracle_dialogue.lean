-- Prove2me | solution 1 for BinaryTM2.compile_adaptive_oracle_dialogue
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:24:43.453403+00:00
-- url     : https://prove2.me/submissions/15e35e0b-1281-40ce-8b31-a8c47fde06fe

import Mathlib
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

/-! The finite-state transport is adapted from the Apache-2.0 Prove2Me proof
of IntConeFPT.oracle_loop. Here every public word is Boolean and the time
and query bounds use HMBinPacking's ordinary and oracle TM2 semantics. -/
set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingBooleanDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

inductive Aux | qs | ta | tb
  deriving DecidableEq

instance : Fintype Aux := ⟨{.qs, .ta, .tb}, fun x => by cases x <;> simp⟩

inductive WL | start | mark | U | U2 | V | ask | R | R2 | R3 | R4
  deriving DecidableEq

instance : Fintype WL :=
  ⟨{.start, .mark, .U, .U2, .V, .ask, .R, .R2, .R3, .R4}, fun x => by cases x <;> simp⟩

variable (M : Turing.TM2ComputableAux Bool Bool)

abbrev Key := M.tm.K ⊕ Aux
@[reducible] def GG : Key M → Type
  | .inl k => M.tm.Γ k
  | .inr _ => Bool
abbrev Lab := M.tm.Λ ⊕ WL
abbrev St := M.tm.σ × Option Bool
abbrev Code := TM2.Stmt (GG M) (Lab M) (St M)

def pack (s : ∀ k, List (M.tm.Γ k)) (qs ta tb : List Bool) : ∀ k, List (GG M k)
  | .inl k => s k
  | .inr .qs => qs
  | .inr .ta => ta
  | .inr .tb => tb

lemma upd_inl (s : ∀ k, List (M.tm.Γ k)) (qs ta tb : List Bool) (k : M.tm.K) (v : List (M.tm.Γ k)) :
    update (pack M s qs ta tb) (.inl k) v = pack M (update s k v) qs ta tb := by
  funext i; rcases i with i | a
  · by_cases h : i = k
    · subst i; simp [pack]
    · simp [pack, update, h]
  · cases a <;> rfl

lemma upd_qs (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .qs) w = pack M s w ta tb := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

lemma upd_ta (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .ta) w = pack M s qs w tb := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

lemma upd_tb (s : ∀ k, List (M.tm.Γ k)) (qs ta tb w : List Bool) :
    update (pack M s qs ta tb) (.inr .tb) w = pack M s qs ta w := by
  funext i; rcases i with i | a
  · rfl
  · cases a <;> rfl

def tr : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Code M
  | .push k f q => .push (.inl k) (fun v => f v.1) (tr q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (tr q)
  | .load f q => .load (fun v => (f v.1, v.2)) (tr q)
  | .branch f q r => .branch (fun v => f v.1) (tr q) (tr r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .mark)

def loc : Option M.tm.Λ → Option (Lab M)
  | none => some (.inr .mark)
  | some l => some (.inl l)

def liftCfg (c : M.tm.Cfg) (qs ta tb : List Bool) : TM2.Cfg (GG M) (Lab M) (St M) :=
  ⟨loc M c.l, (c.var, none), pack M c.stk qs ta tb⟩

lemma trStep (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (s : ∀ k, List (M.tm.Γ k))
    (qs ta tb : List Bool) :
    TM2.stepAux (tr M q) (v, none) (pack M s qs ta tb) =
      liftCfg M (TM2.stepAux q v s) qs ta tb := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [tr, TM2.stepAux, upd_inl]
      exact ih v (update s k (f v :: s k))
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
      simp only [tr, TM2.stepAux, upd_inl, pack]
      exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh => cases h : f v <;> simp [tr, TM2.stepAux, h, ih, jh]
  | goto f => rfl
  | halt => rfl

def prog : Lab M → Code M
  | .inl l => tr M (M.tm.m l)
  | .inr .start =>
      .push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm false) (.goto fun _ => .inl M.tm.main)
  | .inr .mark =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2 == some false)
          (.load (fun v => (v.1, none)) (.goto fun _ => .inr .U))
          (.load (fun v => (v.1, none)) .halt))
  | .inr .U =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2 == some true) (.goto fun _ => .inr .U2)
          (.branch (fun v => v.2 == some false) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .V))
            (.load (fun v => (v.1, none)) .halt)))
  | .inr .U2 =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.push (.inr .ta) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .U)))
  | .inr .V =>
      .pop (.inr .ta) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .qs) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .V)))
          (.goto fun _ => .inr .ask))
  | .inr .ask => .halt
  | .inr .R =>
      .pop (.inl M.tm.k₁) (fun v o => (v.1, o.map M.outputAlphabet))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .ta) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R)))
          (.goto fun _ => .inr .R2))
  | .inr .R2 =>
      .pop (.inr .qs) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inr .tb) (fun v => v.2.getD true) (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R2)))
          (.goto fun _ => .inr .R3))
  | .inr .R3 =>
      .pop (.inr .tb) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.getD true))
            (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R3)))
          (.push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm false) (.goto fun _ => .inr .R4)))
  | .inr .R4 =>
      .pop (.inr .ta) (fun v o => (v.1, o))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.symm (v.2.getD true))
            (.push (.inl M.tm.k₀) (fun _ => M.inputAlphabet.symm true)
              (.load (fun v => (v.1, none)) (.goto fun _ => .inr .R4))))
          (.goto fun _ => .inl M.tm.main))

abbrev loopMachine : Turing.TM2ComputableAux Bool Bool where
  tm :=
    { K := Key M
      k₀ := .inl M.tm.k₀
      k₁ := .inl M.tm.k₁
      Γ := GG M
      Λ := Lab M
      main := .inr .start
      σ := St M
      initialState := (M.tm.initialState, none)
      m := prog M }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet

noncomputable def loopOM : OracleMachine where
  M := loopMachine M
  qs := .inr .qs
  qsAlphabet := Equiv.refl _
  ask := .inr .ask
  resume := .inr .R
  decEqΛ := Classical.decEq _

variable (O : List Bool → List Bool)

abbrev OC := OCfg (loopOM M)

abbrev mk (l : Lab M) (v : St M) (stk : ∀ k, List (GG M k)) : OC M := ⟨some l, v, stk⟩

noncomputable def oIt (n : ℕ) (c : Option (OC M)) : Option (OC M) :=
  (flip Option.bind (oStep (loopOM M) O))^[n] c

def Reach (G : List Bool → Prop) (c c' : OC M) (m : ℕ) : Prop :=
  oIt M O m (some c) = some c' ∧
    ∀ j < m, ∀ e : OC M, oIt M O j (some c) = some e → e.l = some (.inr .ask) →
      G (e.stk (.inr .qs))

lemma oIt_add (m n : ℕ) (c : Option (OC M)) : oIt M O (n + m) c = oIt M O n (oIt M O m c) := by
  unfold oIt; rw [Function.iterate_add_apply]

lemma Reach.refl (G : List Bool → Prop) (c : OC M) : Reach M O G c c 0 :=
  ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

lemma Reach.trans {G : List Bool → Prop} {c c' c'' : OC M} {m n : ℕ}
    (h1 : Reach M O G c c' m) (h2 : Reach M O G c' c'' n) : Reach M O G c c'' (m + n) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, oIt_add, h1.1, h2.1]
  · intro j hj e he hl
    by_cases hjm : j < m
    · exact h1.2 j hjm e he hl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
      rw [oIt_add, h1.1] at he
      exact h2.2 j' (by omega) e he hl

lemma Reach.step_na {G : List Bool → Prop} {c c' : OC M} (h : oStep (loopOM M) O c = some c')
    (hl : c.l ≠ some (.inr .ask)) : Reach M O G c c' 1 := by
  refine ⟨h, ?_⟩
  intro j hj e he hle
  obtain rfl : j = 0 := by omega
  have : e = c := (Option.some.inj he).symm
  subst this
  exact absurd hle hl

lemma oStep_na (c : OC M) (hl : c.l ≠ some (.inr .ask)) :
    oStep (loopOM M) O c = (loopMachine M).tm.step c := by
  unfold oStep
  exact if_neg hl

lemma oStep_lab (L : Lab M) (hL : L ≠ .inr .ask) (v : St M) (stk : ∀ k, List (GG M k)) :
    oStep (loopOM M) O (mk M L v stk) = some (TM2.stepAux (prog M L) v stk) := by
  rw [oStep_na M O _ (fun h => hL (Option.some.inj h))]
  rfl

/-- one step from a non-ask label -/
lemma Reach.lab {G : List Bool → Prop} (L : Lab M) (hL : L ≠ .inr .ask) (v : St M)
    (stk : ∀ k, List (GG M k)) (c' : OC M) (h : TM2.stepAux (prog M L) v stk = c') :
    Reach M O G (mk M L v stk) c' 1 :=
  Reach.step_na M O (by rw [oStep_lab M O L hL]; exact congrArg some h) (fun h' => hL (Option.some.inj h'))

lemma nullIt : ∀ n, (flip Option.bind M.tm.step)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact nullIt n

lemma sim (G : List Bool → Prop) (qs ta tb : List Bool) :
    ∀ n (c d : M.tm.Cfg), (flip Option.bind M.tm.step)^[n] (some c) = some d → (∃ l, c.l = some l) ∨ n = 0 →
      Reach M O G (liftCfg M c qs ta tb) (liftCfg M d qs ta tb) n
  | 0, c, d, h, _ => by
      have he : c = d := Option.some.inj h
      subst d
      exact Reach.refl M O G _
  | n + 1, c, d, h, _ => by
      rw [Function.iterate_succ_apply] at h
      rcases c with ⟨l, v, s⟩
      cases l with
      | none =>
          change (flip Option.bind M.tm.step)^[n] none = some d at h
          rw [nullIt] at h
          contradiction
      | some l =>
          change (flip Option.bind M.tm.step)^[n] (some (TM2.stepAux (M.tm.m l) v s)) = some d at h
          have h1 : Reach M O G (liftCfg M ⟨some l, v, s⟩ qs ta tb)
              (liftCfg M (TM2.stepAux (M.tm.m l) v s) qs ta tb) 1 :=
            Reach.lab M O (.inl l) (by simp) (v, none) _ _ (trStep M _ v s qs ta tb)
          have h2 : Reach M O G (liftCfg M (TM2.stepAux (M.tm.m l) v s) qs ta tb) (liftCfg M d qs ta tb) n := by
            cases n with
            | zero =>
                have he : TM2.stepAux (M.tm.m l) v s = d := Option.some.inj h
                rw [he]; exact Reach.refl M O G _
            | succ n =>
                refine sim G qs ta tb (n + 1) _ d h (Or.inl ?_)
                rcases hc : TM2.stepAux (M.tm.m l) v s with ⟨l', v', s'⟩
                cases l' with
                | none =>
                    rw [hc, Function.iterate_succ_apply] at h
                    change (flip Option.bind M.tm.step)^[n] none = some d at h
                    rw [nullIt] at h
                    contradiction
                | some l' => exact ⟨l', rfl⟩
          have := Reach.trans M O h1 h2
          rwa [Nat.add_comm] at this

end PackingBooleanDialog

set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingBooleanDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : Turing.TM2ComputableAux Bool Bool) (O : List Bool → List Bool) (G : List Bool → Prop)

/-- stacks of `M` holding only an output word -/
def H (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  update (fun _ => []) M.tm.k₁ (w.map M.outputAlphabet.symm)

/-- stacks of `M` holding only an input word -/
def I (w : List Bool) : ∀ k, List (M.tm.Γ k) :=
  update (fun _ => []) M.tm.k₀ (w.map M.inputAlphabet.symm)

lemma H_k1 (w : List Bool) : H M w M.tm.k₁ = w.map M.outputAlphabet.symm := by simp [H]
lemma H_upd (w w' : List Bool) : update (H M w) M.tm.k₁ (w'.map M.outputAlphabet.symm) = H M w' := by
  simp [H]
lemma I_k0 (w : List Bool) : I M w M.tm.k₀ = w.map M.inputAlphabet.symm := by simp [I]
lemma I_upd (w w' : List Bool) : update (I M w) M.tm.k₀ (w'.map M.inputAlphabet.symm) = I M w' := by
  simp [I]
lemma H_nil : H M [] = fun _ => [] := by
  funext k; by_cases h : k = M.tm.k₁ <;> simp [H, h]
lemma I_nil : I M [] = fun _ => [] := by
  funext k; by_cases h : k = M.tm.k₀ <;> simp [I, h]

variable (v1 : M.tm.σ)

lemma U_zero (b : Bool) (w qs ta tb : List Bool) :
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (true :: b :: w)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M w) qs (b :: ta) tb)) 2 := by
  have h1 : Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (true :: b :: w)) qs ta tb))
      (mk M (.inr .U2) (v1, some true) (pack M (H M (b :: w)) qs ta tb)) 1 := by
    apply Reach.lab M O (.inr .U) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Equiv.apply_symm_apply, upd_inl]
    rw [show (M.outputAlphabet.symm b :: List.map (⇑M.outputAlphabet.symm) w) =
      (b :: w).map M.outputAlphabet.symm from rfl, H_upd]
    rfl
  have h2 : Reach M O G (mk M (.inr .U2) (v1, some true) (pack M (H M (b :: w)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M w) qs (b :: ta) tb)) 1 := by
    apply Reach.lab M O (.inr .U2) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
      Equiv.apply_symm_apply, upd_inl, H_upd, upd_ta, Option.getD_some]
    rfl
  exact Reach.trans M O h1 h2

lemma U_loop (q rest qs tb : List Bool) : ∀ ta : List Bool,
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (q.flatMap (fun a => [true, a]) ++ rest)) qs ta tb))
      (mk M (.inr .U) (v1, none) (pack M (H M rest) qs (q.reverse ++ ta) tb)) (2 * q.length) := by
  induction q with
  | nil => intro ta; exact Reach.refl M O G _
  | cons a q ih =>
    intro ta
    have h1 := U_zero M O G v1 a (q.flatMap (fun a => [true, a]) ++ rest) qs ta tb
    have h2 := ih (a :: ta)
    have := Reach.trans M O h1 h2
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc,
      List.length_cons] at this ⊢
    rw [show 2 * (q.length + 1) = 2 + 2 * q.length by ring]
    exact this

lemma U_one (w qs ta tb : List Bool) :
    Reach M O G (mk M (.inr .U) (v1, none) (pack M (H M (false :: w)) qs ta tb))
      (mk M (.inr .V) (v1, none) (pack M (H M w) qs ta tb)) 1 := by
  apply Reach.lab M O (.inr .U) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma markDone (w : List Bool) :
    Reach M O G (mk M (.inr .mark) (v1, none) (pack M (H M (true :: w)) [] [] []))
      (⟨none, (v1, none), pack M (H M w) [] [] []⟩ : OC M) 1 := by
  apply Reach.lab M O (.inr .mark) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma markMore (w : List Bool) :
    Reach M O G (mk M (.inr .mark) (v1, none) (pack M (H M (false :: w)) [] [] []))
      (mk M (.inr .U) (v1, none) (pack M (H M w) [] [] [])) 1 := by
  apply Reach.lab M O (.inr .mark) (by simp)
  simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
    Equiv.apply_symm_apply, upd_inl, H_upd]
  rfl

lemma V_loop (s : ∀ k, List (M.tm.Γ k)) (tb : List Bool) : ∀ ta qs : List Bool,
    Reach M O G (mk M (.inr .V) (v1, none) (pack M s qs ta tb))
      (mk M (.inr .ask) (v1, none) (pack M s (ta.reverse ++ qs) [] tb)) (ta.length + 1) := by
  intro ta
  induction ta with
  | nil =>
    intro qs
    apply Reach.lab M O (.inr .V) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_ta]
    rfl
  | cons a ta ih =>
    intro qs
    have h1 : Reach M O G (mk M (.inr .V) (v1, none) (pack M s qs (a :: ta) tb))
        (mk M (.inr .V) (v1, none) (pack M s (a :: qs) ta tb)) 1 := by
      apply Reach.lab M O (.inr .V) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_ta, upd_qs, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: qs))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show ta.length + 1 + 1 = 1 + (ta.length + 1) by ring]
    exact this

lemma ask_step (s : ∀ k, List (M.tm.Γ k)) (q ta tb : List Bool) (v : St M) (hG : G q) :
    Reach M O G (mk M (.inr .ask) v (pack M s q ta tb))
      (mk M (.inr .R) v (pack M s (O q) ta tb)) 1 := by
  refine ⟨?_, ?_⟩
  · show oStep (loopOM M) O (mk M (.inr .ask) v (pack M s q ta tb)) = _
    have h : oStep (loopOM M) O (mk M (.inr .ask) v (pack M s q ta tb)) =
        some ⟨some (.inr .R), v, update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id)⟩ := by
      unfold oStep
      exact if_pos rfl
    refine h.trans (congrArg some ?_)
    show (⟨some (.inr .R), v, _⟩ : OC M) = ⟨some (.inr .R), v, _⟩
    congr 1
    funext i
    rcases i with i | a
    · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inl i) = _
      refine (Function.update_of_ne (by simp) _ _).trans ?_
      rfl
    · cases a
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .qs) = _
        rw [Function.update_self, List.map_id, List.map_id]
        rfl
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .ta) = _
        refine (Function.update_of_ne (by simp) _ _).trans ?_
        rfl
      · show update (pack M s q ta tb) (.inr .qs) ((O (q.map id)).map id) (.inr .tb) = _
        refine (Function.update_of_ne (by simp) _ _).trans ?_
        rfl
  · intro j hj e he _
    obtain rfl : j = 0 := by omega
    have : e = mk M (.inr .ask) v (pack M s q ta tb) := (Option.some.inj he).symm
    subst this
    exact hG

lemma R_loop (qs tb : List Bool) : ∀ st ta : List Bool,
    Reach M O G (mk M (.inr .R) (v1, none) (pack M (H M st) qs ta tb))
      (mk M (.inr .R2) (v1, none) (pack M (H M []) qs (st.reverse ++ ta) tb)) (st.length + 1) := by
  intro st
  induction st with
  | nil =>
    intro ta
    apply Reach.lab M O (.inr .R) (by simp)
    simp only [prog, TM2.stepAux, pack, H_k1, List.map_nil, List.head?_nil, List.tail_nil, Option.map_none,
      upd_inl]
    rw [show ([] : List (M.tm.Γ M.tm.k₁)) = ([] : List Bool).map M.outputAlphabet.symm from rfl, H_upd]
    rfl
  | cons a st ih =>
    intro ta
    have h1 : Reach M O G (mk M (.inr .R) (v1, none) (pack M (H M (a :: st)) qs ta tb))
        (mk M (.inr .R) (v1, none) (pack M (H M st) qs (a :: ta) tb)) 1 := by
      apply Reach.lab M O (.inr .R) (by simp)
      simp only [prog, TM2.stepAux, pack, H_k1, List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Equiv.apply_symm_apply, upd_inl, H_upd, upd_ta, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: ta))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show st.length + 1 + 1 = 1 + (st.length + 1) by ring]
    exact this

lemma R2_loop (s : ∀ k, List (M.tm.Γ k)) (ta : List Bool) : ∀ qs tb : List Bool,
    Reach M O G (mk M (.inr .R2) (v1, none) (pack M s qs ta tb))
      (mk M (.inr .R3) (v1, none) (pack M s [] ta (qs.reverse ++ tb))) (qs.length + 1) := by
  intro qs
  induction qs with
  | nil =>
    intro tb
    apply Reach.lab M O (.inr .R2) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_qs]
    rfl
  | cons a qs ih =>
    intro tb
    have h1 : Reach M O G (mk M (.inr .R2) (v1, none) (pack M s (a :: qs) ta tb))
        (mk M (.inr .R2) (v1, none) (pack M s qs ta (a :: tb))) 1 := by
      apply Reach.lab M O (.inr .R2) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_qs, upd_tb, Option.getD_some]
      rfl
    have := Reach.trans M O h1 (ih (a :: tb))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show qs.length + 1 + 1 = 1 + (qs.length + 1) by ring]
    exact this

lemma R3_loop (qs ta : List Bool) : ∀ tb w : List Bool,
    Reach M O G (mk M (.inr .R3) (v1, none) (pack M (I M w) qs ta tb))
      (mk M (.inr .R4) (v1, none) (pack M (I M (false :: (tb.reverse ++ w))) qs ta [])) (tb.length + 1) := by
  intro tb
  induction tb with
  | nil =>
    intro w
    apply Reach.lab M O (.inr .R3) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_tb, upd_inl, I_k0]
    rw [show M.inputAlphabet.symm false :: List.map (⇑M.inputAlphabet.symm) w =
      (false :: w).map M.inputAlphabet.symm from rfl, I_upd]
    rfl
  | cons a tb ih =>
    intro w
    have h1 : Reach M O G (mk M (.inr .R3) (v1, none) (pack M (I M w) qs ta (a :: tb)))
        (mk M (.inr .R3) (v1, none) (pack M (I M (a :: w)) qs ta tb)) 1 := by
      apply Reach.lab M O (.inr .R3) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_tb, upd_inl, I_k0,
        Option.getD_some]
      rw [show M.inputAlphabet.symm a :: List.map (⇑M.inputAlphabet.symm) w =
        (a :: w).map M.inputAlphabet.symm from rfl, I_upd]
      rfl
    have := Reach.trans M O h1 (ih (a :: w))
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, List.length_cons] at this ⊢
    rw [show tb.length + 1 + 1 = 1 + (tb.length + 1) by ring]
    exact this

lemma R4_loop (qs tb : List Bool) : ∀ ta w : List Bool,
    Reach M O G (mk M (.inr .R4) (v1, none) (pack M (I M w) qs ta tb))
      (mk M (.inl M.tm.main) (v1, none)
        (pack M (I M (ta.reverse.flatMap (fun a => [true, a]) ++ w)) qs [] tb)) (ta.length + 1) := by
  intro ta
  induction ta with
  | nil =>
    intro w
    apply Reach.lab M O (.inr .R4) (by simp)
    simp only [prog, TM2.stepAux, pack, List.head?_nil, List.tail_nil, upd_ta]
    rfl
  | cons a ta ih =>
    intro w
    have h1 : Reach M O G (mk M (.inr .R4) (v1, none) (pack M (I M w) qs (a :: ta) tb))
        (mk M (.inr .R4) (v1, none) (pack M (I M (true :: a :: w)) qs ta tb)) 1 := by
      apply Reach.lab M O (.inr .R4) (by simp)
      simp only [prog, TM2.stepAux, pack, List.head?_cons, List.tail_cons, upd_ta, upd_inl, I_k0,
        Option.getD_some]
      rw [show M.inputAlphabet.symm a :: List.map (⇑M.inputAlphabet.symm) w =
        (a :: w).map M.inputAlphabet.symm from rfl, I_upd, I_k0,
        show M.inputAlphabet.symm true :: List.map (⇑M.inputAlphabet.symm) (a :: w) =
        (true :: a :: w).map M.inputAlphabet.symm from rfl, I_upd]
      rfl
    have := Reach.trans M O h1 (ih (true :: a :: w))
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
      List.cons_append, List.nil_append, List.length_cons, List.append_nil] at this ⊢
    rw [show ta.length + 1 + 1 = 1 + (ta.length + 1) by ring]
    exact this

end PackingBooleanDialog

set_option autoImplicit false

open Turing HMBinPacking Function

namespace PackingBooleanDialog

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (M : Turing.TM2ComputableAux Bool Bool) (O : List Bool → List Bool) (G : List Bool → Prop)

def fr (x y : List Bool) : List Bool := x.flatMap (fun a => [true, a]) ++ false :: y

/-- configuration at the start of a round -/
abbrev roundCfg (σ : List Bool) : OC M :=
  mk M (.inl M.tm.main) (M.tm.initialState, none) (pack M (I M σ) [] [] [])

lemma initList_stk (σ : List Bool) : (initList M.tm (σ.map M.inputAlphabet.invFun)).stk = I M σ := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [initList, I]
  · simp [initList, I, h]

lemma haltList_stk (u : List Bool) : (haltList M.tm (u.map M.outputAlphabet.invFun)).stk = H M u := by
  funext k
  by_cases h : k = M.tm.k₁
  · subst h; simp [haltList, H]
  · simp [haltList, H, h]

lemma lift_init (σ : List Bool) :
    liftCfg M (initList M.tm (σ.map M.inputAlphabet.invFun)) [] [] [] = roundCfg M σ := by
  show (⟨loc M (some M.tm.main), (M.tm.initialState, none),
    pack M (initList M.tm (σ.map M.inputAlphabet.invFun)).stk [] [] []⟩ : OC M) = _
  rw [initList_stk]
  rfl

lemma lift_halt (u : List Bool) :
    liftCfg M (haltList M.tm (u.map M.outputAlphabet.invFun)) [] [] [] =
      mk M (.inr .mark) (M.tm.initialState, none) (pack M (H M u) [] [] []) := by
  show (⟨loc M none, (M.tm.initialState, none),
    pack M (haltList M.tm (u.map M.outputAlphabet.invFun)).stk [] [] []⟩ : OC M) = _
  rw [haltList_stk]
  rfl

lemma loop_halt_stk (out : List Bool) :
    (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk =
      pack M (H M out) [] [] [] := by
  funext i
  rcases i with i | a
  · by_cases h : i = M.tm.k₁
    · subst h; simp [haltList, pack, H]
    · simp [haltList, pack, H, h]
  · cases a <;> simp [haltList, pack]

lemma loop_init_stk (inp : List Bool) :
    (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm)).stk =
      pack M (I M inp) [] [] [] := by
  funext i
  rcases i with i | a
  · by_cases h : i = M.tm.k₀
    · subst h; simp [initList, pack, I]
    · simp [initList, pack, I, h]
  · cases a <;> simp [initList, pack]

theorem round (σ q st : List Bool) (n : ℕ)
    (hrun : (flip Option.bind M.tm.step)^[n] (some (initList M.tm (σ.map M.inputAlphabet.invFun))) =
      some (haltList M.tm ((false :: fr q st).map M.outputAlphabet.invFun)))
    (hG : G q) :
    Reach M O G (roundCfg M σ) (roundCfg M (fr st (O q)))
      ((n+1) + (2 * q.length + (1 + ((q.length + 1) + (1 + ((st.length + 1) + (((O q).length + 1) +
        (((O q).length + 1) + (st.length + 1))))))))) := by
  have h0 := sim M O G [] [] [] n _ _ hrun (Or.inl ⟨M.tm.main, rfl⟩)
  rw [lift_init, lift_halt] at h0
  have h0' := Reach.trans M O h0 (markMore M O G M.tm.initialState (fr q st))
  have h1 := U_loop M O G M.tm.initialState q (false :: st) [] [] []
  have h2 := U_one M O G M.tm.initialState st [] (q.reverse ++ []) []
  have h3 := V_loop M O G M.tm.initialState (H M st) [] (q.reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  have h4 := ask_step M O G (H M st) q [] [] (M.tm.initialState, none) hG
  have h5 := R_loop M O G M.tm.initialState (O q) [] st []
  simp only [List.append_nil] at h1 h5
  rw [H_nil, ← I_nil] at h5
  have h6 := R2_loop M O G M.tm.initialState (I M []) st.reverse (O q) []
  have h7 := R3_loop M O G M.tm.initialState [] st.reverse ((O q).reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h6 h7
  have h8 := R4_loop M O G M.tm.initialState [] [] st.reverse (false :: O q)
  simp only [List.reverse_reverse, List.length_reverse] at h8
  exact Reach.trans M O h0' (Reach.trans M O h1 (Reach.trans M O h2 (Reach.trans M O h3
    (Reach.trans M O h4 (Reach.trans M O h5 (Reach.trans M O h6 (Reach.trans M O h7 h8)))))))

theorem lastRound (σ out : List Bool) (n : ℕ)
    (hrun : (flip Option.bind M.tm.step)^[n] (some (initList M.tm (σ.map M.inputAlphabet.invFun))) =
      some (haltList M.tm ((true :: out).map M.outputAlphabet.invFun))) :
    Reach M O G (roundCfg M σ)
      (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)) (n + 1) := by
  have h0 := sim M O G [] [] [] n _ _ hrun (Or.inl ⟨M.tm.main, rfl⟩)
  rw [lift_init, lift_halt] at h0
  have h1 := markDone M O G M.tm.initialState out
  have hfin : (⟨none, (M.tm.initialState, none), pack M (H M out) [] [] []⟩ : OC M) =
      haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm) := by
    show (⟨none, (M.tm.initialState, none), pack M (H M out) [] [] []⟩ : OC M) =
      ⟨none, (M.tm.initialState, none),
        (haltList (loopMachine M).tm (out.map (loopMachine M).outputAlphabet.symm)).stk⟩
    rw [loop_halt_stk]
  rw [hfin] at h1
  exact Reach.trans M O h0 h1

theorem startStep (inp : List Bool) :
    Reach M O G (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm))
      (roundCfg M (false :: inp)) 1 := by
  have hinit : initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm) =
      mk M (.inr .start) (M.tm.initialState, none) (pack M (I M inp) [] [] []) := by
    show (⟨some (.inr .start), (M.tm.initialState, none),
      (initList (loopMachine M).tm (inp.map (loopMachine M).inputAlphabet.symm)).stk⟩ : OC M) = _
    rw [loop_init_stk]
  rw [hinit]
  apply Reach.lab M O (.inr .start) (by simp)
  simp only [prog, TM2.stepAux, pack, upd_inl, I_k0]
  rw [show M.inputAlphabet.symm false :: List.map (⇑M.inputAlphabet.symm) inp =
    (false :: inp).map M.inputAlphabet.symm from rfl, I_upd]
  rfl

end PackingBooleanDialog

open Turing HMBinPacking Function PackingBooleanDialog

theorem solution (M : Turing.TM2ComputableAux Bool Bool) :
    let frame := fun (x y : List Bool) => x.flatMap (fun b => [true,b]) ++ false::y
    ∃ OM : HMBinPacking.OracleMachine,
      ∀ (O : List Bool → List Bool) (inp out : List Bool) (R T Q S : ℕ)
        (σ q st : ℕ → List Bool), σ 0 = false::inp →
        (∀ i < R, HMBinPacking.OutputsWithin M (σ i) (false::frame (q i) (st i)) T ∧
          (q i).length ≤ Q ∧ (st i).length ≤ S ∧ (O (q i)).length ≤ S ∧
          σ (i+1) = frame (st i) (O (q i))) →
        HMBinPacking.OutputsWithin M (σ R) (true::out) T →
        HMBinPacking.ORunsWithin OM O inp out ((R+1)*(T+3*Q+4*S+12)+1) Q := by
  intro frame
  refine ⟨loopOM M,?_⟩
  intro O inp out R T Q S σ q st hstart rounds last
  let G := fun w : List Bool=>w.length≤Q
  let B := T+3*Q+4*S+12
  have run (x y : List Bool) (h : OutputsWithin M x y T) :
      ∃ n ≤ T, (flip Option.bind M.tm.step)^[n] (some (initList M.tm (x.map M.inputAlphabet.invFun))) =
        some (haltList M.tm (y.map M.outputAlphabet.invFun)) := by
    obtain ⟨w⟩:=h; exact ⟨w.steps,w.steps_le_m,w.evals_in_steps⟩
  have roundsReach (i : ℕ) (hi : i≤R) : ∃ n ≤ i*B, Reach M O G (roundCfg M (σ 0)) (roundCfg M (σ i)) n := by
    induction i with
    | zero => exact ⟨0,by simp,Reach.refl M O G _⟩
    | succ i ih =>
      obtain ⟨nn,hN,hp⟩:= ih (by omega)
      obtain ⟨hw,hq,hs,ha,hnext⟩:=rounds i (by omega)
      obtain ⟨j,hj,hr⟩ := run _ _ hw
      have rr := round M O G (σ i) (q i) (st i) j hr hq
      change σ (i+1)=fr (st i) (O (q i)) at hnext
      rw [←hnext] at rr
      refine ⟨_,?_,Reach.trans M O hp rr⟩
      rw [show (i+1)*B=i*B+B by ring]; dsimp only [B] at *; omega
  obtain ⟨n,hn,hp⟩:=roundsReach R le_rfl
  obtain ⟨j,hj,hr⟩:=run _ _ last
  have finish:=lastRound M O G (σ R) out j hr
  have start:=startStep M O G inp
  rw [←hstart] at start
  have h:= Reach.trans M O start (Reach.trans M O hp finish)
  refine ⟨_,?_,h.1,h.2⟩
  change 1+(n+(j+1)) ≤ (R+1)*B+1
  rw [show (R+1)*B=R*B+B by ring]; dsimp only [B] at *; omega
