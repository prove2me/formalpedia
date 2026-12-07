-- Prove2me | solution 1 for EnvelopeMSLP.display_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:57:19.446065+00:00
-- url     : https://prove2.me/submissions/54f887e4-1641-46d1-9e5d-12a756941a9c

import Mathlib
import Definitions.hex_4e.hex_98.Def_EnvelopeMSLP_MSLP_value
import Definitions.hex_fa.hex_75.Def_EnvelopeMSLP_MSLP_postValue

open Matrix

namespace EnvelopeMSLP.Display8Aux
open EnvelopeMSLP

/-! ### Extended-real helpers -/

lemma coe_add_sSup (c : ℝ) (S : Set EReal) :
    (c : EReal) + sSup S = sSup ((fun v => (c : EReal) + v) '' S) := by
  refine Monotone.map_sSup_of_continuousAt (f := fun v => (c : EReal) + v) ?_
    (fun a b h => add_le_add le_rfl h) (EReal.add_bot _)
  exact (EReal.continuousAt_add (p := ((c : EReal), sSup S)) (Or.inl (EReal.coe_ne_top c))
    (Or.inl (EReal.coe_ne_bot c))).comp (continuousAt_const.prodMk continuousAt_id)

lemma coe_mul_sSup {w : ℝ} (hw : 0 < w) (S : Set EReal) :
    (w : EReal) * sSup S = sSup ((fun v => (w : EReal) * v) '' S) := by
  have hw0 : (w : EReal) ≠ 0 := by exact_mod_cast hw.ne'
  refine Monotone.map_sSup_of_continuousAt (f := fun v => (w : EReal) * v) ?_
    (fun a b h => mul_le_mul_of_nonneg_left h (by exact_mod_cast hw.le))
    (EReal.coe_mul_bot_of_pos hw)
  exact (EReal.continuousAt_mul (p := ((w : EReal), sSup S)) (Or.inl hw0) (Or.inl hw0)
    (Or.inl (EReal.coe_ne_bot w)) (Or.inl (EReal.coe_ne_top w))).comp
    (continuousAt_const.prodMk continuousAt_id)

lemma coe_sum' {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

lemma sum_sSup_le {α : Type*} (J : Finset α) (S : α → Set EReal) :
    ∑ j ∈ J, sSup (S j) ≤
      sSup {s | ∃ z : α → EReal, (∀ j ∈ J, z j ∈ S j) ∧ s = ∑ j ∈ J, z j} := by
  classical
  induction J using Finset.induction_on with
  | empty => exact le_sSup ⟨0, by simp, by simp⟩
  | insert j J hj ih =>
    rw [Finset.sum_insert hj]
    refine EReal.add_le_of_forall_lt fun a' ha' b' hb' => ?_
    obtain ⟨z0, hz0, ha'z⟩ := lt_sSup_iff.1 ha'
    obtain ⟨s, ⟨z, hz, rfl⟩, hbs⟩ := lt_sSup_iff.1 (lt_of_lt_of_le hb' ih)
    refine le_sSup_of_le (b := z0 + ∑ x ∈ J, z x) ⟨Function.update z j z0, ?_, ?_⟩
      (add_le_add ha'z.le hbs.le)
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk'
      · simpa using hz0
      · rw [Function.update_of_ne (by rintro rfl; exact hj hk')]; exact hz k hk'
    · rw [Finset.sum_insert hj, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hj hk)]

/-! ### Histories and conditional expectations -/

variable {T : ℕ} {Ω : Type*} [Fintype Ω] (P : MSLP T Ω)

lemma sh_refl (i : Fin (T + 1)) (ω : Ω) : P.SameHistory i ω ω := fun _ _ => rfl

lemma sh_symm {i : Fin (T + 1)} {a b : Ω} (h : P.SameHistory i a b) : P.SameHistory i b a :=
  fun s hs => (h s hs).symm

lemma sh_trans {i : Fin (T + 1)} {a b c : Ω} (h1 : P.SameHistory i a b)
    (h2 : P.SameHistory i b c) : P.SameHistory i a c :=
  fun s hs => (h1 s hs).trans (h2 s hs)

lemma sh_mono {i j : Fin (T + 1)} (hij : i ≤ j) {a b : Ω} (h : P.SameHistory j a b) :
    P.SameHistory i a b :=
  fun s hs => h s (lt_of_lt_of_le hs hij)

lemma sh_zero (a b : Ω) : P.SameHistory 0 a b := fun s hs => absurd hs (Fin.not_lt_zero _)

open Classical in
/-- the history class of `ω` at level `i` -/
noncomputable def C (i : Fin (T + 1)) (ω : Ω) : Finset Ω :=
  Finset.univ.filter (P.SameHistory i ω)

lemma mem_C {i : Fin (T + 1)} {ω ω' : Ω} : ω' ∈ C P i ω ↔ P.SameHistory i ω ω' := by
  simp [C]

lemma C_eq {i : Fin (T + 1)} {a b : Ω} (h : P.SameHistory i a b) : C P i a = C P i b := by
  ext x
  simp only [mem_C]
  exact ⟨fun h' => sh_trans P (sh_symm P h) h', fun h' => sh_trans P h h'⟩

lemma C_sub {j k : Fin (T + 1)} (hjk : j ≤ k) {ω a : Ω} (ha : a ∈ C P j ω) :
    C P k a ⊆ C P j ω := by
  intro b hb
  rw [mem_C] at *
  exact sh_trans P ha (sh_mono P hjk hb)

noncomputable def mass (i : Fin (T + 1)) (ω : Ω) : ℝ := ∑ ω' ∈ C P i ω, P.p ω'

lemma mass_pos (i : Fin (T + 1)) (ω : Ω) : 0 < mass P i ω :=
  Finset.sum_pos (fun _ _ => P.hp_pos _) ⟨ω, (mem_C P).2 (sh_refl P i ω)⟩

/-- real conditional expectation -/
noncomputable def E (i : Fin (T + 1)) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ ω' ∈ C P i ω, P.p ω' / mass P i ω * f ω'

lemma condExp_eq (i : Fin (T + 1)) (f : Ω → EReal) (ω : Ω) :
    P.condExp i f ω = ∑ ω' ∈ C P i ω, ((P.p ω' / mass P i ω : ℝ) : EReal) * f ω' := rfl

lemma coe_E (i : Fin (T + 1)) (f : Ω → ℝ) (ω : Ω) :
    ((E P i f ω : ℝ) : EReal) =
      ∑ ω' ∈ C P i ω, ((P.p ω' / mass P i ω : ℝ) : EReal) * (f ω' : EReal) := by
  rw [E, coe_sum']
  simp only [EReal.coe_mul]

lemma E_add (i : Fin (T + 1)) (f g : Ω → ℝ) (ω : Ω) :
    E P i (fun x => f x + g x) ω = E P i f ω + E P i g ω := by
  simp only [E, mul_add, Finset.sum_add_distrib]

lemma E_congr {i : Fin (T + 1)} {f g : Ω → ℝ} {ω1 ω2 : Ω} (hC : C P i ω1 = C P i ω2)
    (hfg : ∀ x ∈ C P i ω2, f x = g x) : E P i f ω1 = E P i g ω2 := by
  unfold E mass
  rw [hC]
  exact Finset.sum_congr rfl fun x hx => by rw [hfg x hx]

open Classical in
lemma tower {j k : Fin (T + 1)} (hjk : j ≤ k) (f : Ω → ℝ) (ω : Ω) :
    E P j (fun a => E P k f a) ω = E P j f ω := by
  have h1 : ∀ a ∈ C P j ω, E P k f a =
      ∑ b ∈ C P j ω, if P.SameHistory k b a then P.p b / mass P k b * f b else 0 := by
    intro a ha
    rw [← Finset.sum_filter, E]
    refine Finset.sum_congr ?_ fun b hb => ?_
    · ext b
      simp only [Finset.mem_filter, mem_C]
      exact ⟨fun hb => ⟨sh_trans P ((mem_C P).1 ha) (sh_mono P hjk hb), sh_symm P hb⟩,
        fun hb => sh_symm P hb.2⟩
    · rw [mass, mass, C_eq P (sh_symm P (Finset.mem_filter.1 hb).2)]
  have h2 : ∀ b ∈ C P j ω, (∑ a ∈ C P j ω, if P.SameHistory k b a then P.p a else 0)
      = mass P k b := by
    intro b hb
    rw [← Finset.sum_filter, mass]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, mem_C]
    exact ⟨fun ha => ha.2, fun ha => ⟨sh_trans P ((mem_C P).1 hb) (sh_mono P hjk ha), ha⟩⟩
  show ∑ a ∈ C P j ω, P.p a / mass P j ω * E P k f a = ∑ b ∈ C P j ω, P.p b / mass P j ω * f b
  rw [Finset.sum_congr rfl fun a ha => by rw [h1 a ha]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hm := mass_pos P k b
  have h3 : ∀ a ∈ C P j ω, P.p a / mass P j ω *
      (if P.SameHistory k b a then P.p b / mass P k b * f b else 0) =
      (if P.SameHistory k b a then P.p a else 0) * (P.p b / mass P k b * f b / mass P j ω) := by
    intro a _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h3, ← Finset.sum_mul, h2 b hb]
  field_simp

/-! ### Paths, tails, feasibility -/

lemma path_zero (a : Fin (P.n 0) → ℝ) (π : P.Policy) (ω : Ω) : P.path a π ω 0 = a := rfl

lemma path_succ (a : Fin (P.n 0) → ℝ) (π : P.Policy) (ω : Ω) (s : Fin T) :
    P.path a π ω s.succ = π s ω := rfl

lemma path_congr {a a' : Fin (P.n 0) → ℝ} {π π' : P.Policy} {ω ω' : Ω} (j : Fin (T + 1))
    (h0 : j = 0 → a = a') (hs : ∀ s : Fin T, s.succ = j → π s ω = π' s ω') :
    P.path a π ω j = P.path a' π' ω' j := by
  cases j using Fin.cases with
  | zero => exact h0 rfl
  | succ s => exact hs s rfl

lemma exists_path (j : Fin (T + 1)) (x : Fin (P.n j) → ℝ) :
    ∃ (a : Fin (P.n 0) → ℝ) (π : P.Policy), ∀ ω, P.path a π ω j = x := by
  cases j using Fin.cases with
  | zero => exact ⟨x, 0, fun _ => rfl⟩
  | succ s =>
    refine ⟨0, Function.update (0 : P.Policy) s (fun _ => x), fun ω => ?_⟩
    rw [path_succ, Function.update_self]

noncomputable def stg (θ : ℝ) (t : Fin T) (π : P.Policy) (ω : Ω) : ℝ :=
  P.c t θ (P.ξ t ω) ⬝ᵥ π t ω

noncomputable def tail (θ : ℝ) (i : Fin (T + 1)) (π : P.Policy) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin T => i ≤ t.castSucc), stg P θ t π ω

lemma tail_last (θ : ℝ) (π : P.Policy) (ω : Ω) : tail P θ (Fin.last T) π ω = 0 := by
  unfold tail
  rw [Finset.sum_eq_zero]
  intro t ht
  simp only [Finset.mem_filter] at ht
  exact absurd ht.2 (not_le.2 (Fin.castSucc_lt_last t))

lemma tail_castSucc (θ : ℝ) (t : Fin T) (π : P.Policy) (ω : Ω) :
    tail P θ t.castSucc π ω = stg P θ t π ω + tail P θ t.succ π ω := by
  unfold tail
  have : Finset.univ.filter (fun s : Fin T => t.castSucc ≤ s.castSucc) =
      insert t (Finset.univ.filter (fun s : Fin T => t.succ ≤ s.castSucc)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  rw [this, Finset.sum_insert]
  simp [Fin.le_def]

/-- the stage-`t` constraint at the node of `ω` -/
def StepOK (θ : ℝ) (t : Fin T) (ω : Ω) (y : Fin (P.n t.succ) → ℝ)
    (x : Fin (P.n t.castSucc) → ℝ) : Prop :=
  P.W t θ (P.ξ t ω) *ᵥ y + P.Tmat t θ (P.ξ t ω) *ᵥ x ≤ P.h t θ (P.ξ t ω)

/-- `π` is a feasible continuation from level `i`, decision `x`, on the class of `ω` -/
def Feas (θ : ℝ) (i : Fin (T + 1)) (a : Fin (P.n 0) → ℝ) (x : Fin (P.n i) → ℝ) (ω : Ω)
    (π : P.Policy) : Prop :=
  (∀ ω', P.SameHistory i ω ω' → P.path a π ω' i = x) ∧
  (∀ t : Fin T, i ≤ t.castSucc → ∀ ω1 ω2, P.SameHistory i ω ω1 →
    P.SameHistory t.succ ω1 ω2 → π t ω1 = π t ω2) ∧
  (∀ t : Fin T, i ≤ t.castSucc → ∀ ω', P.SameHistory i ω ω' →
    StepOK P θ t ω' (π t ω') (P.path a π ω' t.castSucc))

def Vals (θ : ℝ) (i : Fin (T + 1)) (x : Fin (P.n i) → ℝ) (ω : Ω) : Set EReal :=
  {v | ∃ a π, Feas P θ i a x ω π ∧ v = ((E P i (tail P θ i π) ω : ℝ) : EReal)}

lemma postValue_last (θ : ℝ) (x : Fin (P.n (Fin.last T)) → ℝ) (ω : Ω) :
    P.postValue θ (Fin.last T) x ω = 0 := by
  simp [MSLP.postValue]

lemma postValue_castSucc (θ : ℝ) (t : Fin T) (x : Fin (P.n t.castSucc) → ℝ) (ω : Ω) :
    P.postValue θ t.castSucc x ω =
      P.condExp t.castSucc (P.stageStep θ t (P.postValue θ t.succ) x) ω := by
  simp only [MSLP.postValue, Fin.reverseInduction_castSucc]

lemma claim_last (θ : ℝ) (x : Fin (P.n (Fin.last T)) → ℝ) (ω : Ω) :
    P.postValue θ (Fin.last T) x ω = sSup (Vals P θ (Fin.last T) x ω) := by
  rw [postValue_last]
  have hE : ∀ π, E P (Fin.last T) (tail P θ (Fin.last T) π) ω = 0 := by
    intro π; simp [E, tail_last]
  refine le_antisymm ?_ (sSup_le ?_)
  · obtain ⟨a, π, hπ⟩ := exists_path P (Fin.last T) x
    refine le_sSup ⟨a, π, ⟨fun ω' _ => hπ ω', ?_, ?_⟩, by rw [hE]; rfl⟩
    · exact fun t ht => absurd ht (not_le.2 (Fin.castSucc_lt_last t))
    · exact fun t ht => absurd ht (not_le.2 (Fin.castSucc_lt_last t))
  · rintro v ⟨a, π, _, rfl⟩
    rw [hE]; rfl

noncomputable def argmaxOn (g : Ω → ℝ) (s : Finset Ω) (d : Ω) : Ω :=
  if h : s.Nonempty then Classical.choose (Finset.exists_max_image s g h) else d

lemma argmaxOn_spec (g : Ω → ℝ) {s : Finset Ω} (d : Ω) (h : s.Nonempty) :
    argmaxOn g s d ∈ s ∧ ∀ b ∈ s, g b ≤ g (argmaxOn g s d) := by
  rw [argmaxOn, dif_pos h]
  exact Classical.choose_spec (Finset.exists_max_image s g h)

lemma argmaxOn_congr (g : Ω → ℝ) {s : Finset Ω} (d d' : Ω) (h : s.Nonempty) :
    argmaxOn g s d = argmaxOn g s d' := by
  rw [argmaxOn, argmaxOn, dif_pos h, dif_pos h]

lemma claim_step (θ : ℝ) (t : Fin T)
    (IH : ∀ y ω, P.postValue θ t.succ y ω = sSup (Vals P θ t.succ y ω))
    (x : Fin (P.n t.castSucc) → ℝ) (ω : Ω) :
    P.postValue θ t.castSucc x ω = sSup (Vals P θ t.castSucc x ω) := by
  have hts : t.castSucc ≤ t.succ := Fin.castSucc_le_succ t
  have hxi : ∀ {b c : Ω}, P.SameHistory t.succ b c → P.ξ t b = P.ξ t c :=
    fun h => h t Fin.castSucc_lt_succ
  -- value of a continuation at the node of `ω'`
  let val : P.Policy → Ω → ℝ := fun π ω' => stg P θ t π ω' + E P t.succ (tail P θ t.succ π) ω'
  let V : Ω → Set EReal := fun ω' => {v | ∃ a π, StepOK P θ t ω' (π t ω') x ∧
    Feas P θ t.succ a (π t ω') ω' π ∧ v = ((val π ω' : ℝ) : EReal)}
  have hEval : ∀ π, E P t.castSucc (val π) ω = E P t.castSucc (tail P θ t.castSucc π) ω := by
    intro π
    have : tail P θ t.castSucc π = fun ω' => stg P θ t π ω' + tail P θ t.succ π ω' := by
      funext ω'; exact tail_castSucc P θ t π ω'
    rw [this, E_add, E_add, tower P hts]
  -- one stage step is the sup of continuation values
  have hS1 : ∀ ω', P.stageStep θ t (P.postValue θ t.succ) x ω' = sSup (V ω') := by
    intro ω'
    unfold MSLP.stageStep
    refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro v ⟨y, hy, rfl⟩
      rw [IH y ω', coe_add_sSup]
      refine sSup_le ?_
      rintro _ ⟨u, ⟨a, π, hF, rfl⟩, rfl⟩
      have hy' : π t ω' = y := hF.1 ω' (sh_refl P _ _)
      subst hy'
      exact le_sSup ⟨a, π, hy, hF, by simp [val, stg, EReal.coe_add]⟩
    · rintro v ⟨a, π, hS, hF, rfl⟩
      refine le_sSup_of_le (b := ((P.c t θ (P.ξ t ω') ⬝ᵥ π t ω' : ℝ) : EReal) +
        P.postValue θ t.succ (π t ω') ω') ⟨π t ω', hS, rfl⟩ ?_
      rw [IH, show val π ω' = stg P θ t π ω' + E P t.succ (tail P θ t.succ π) ω' from rfl,
        EReal.coe_add]
      exact add_le_add le_rfl (le_sSup ⟨a, π, hF, rfl⟩)
  rw [postValue_castSucc, condExp_eq]
  rw [Finset.sum_congr rfl fun ω' _ => by rw [hS1 ω', coe_mul_sSup (div_pos (P.hp_pos ω')
    (mass_pos P _ ω)) (V ω')]]
  refine le_antisymm ?_ (sSup_le ?_)
  · -- gluing per-class continuations into one policy
    refine le_trans (sum_sSup_le _ _) (sSup_le ?_)
    rintro _ ⟨z, hz, rfl⟩
    have hc : ∀ ω', ∃ (a : Fin (P.n 0) → ℝ) (π : P.Policy), ω' ∈ C P t.castSucc ω →
        (StepOK P θ t ω' (π t ω') x ∧ Feas P θ t.succ a (π t ω') ω' π ∧
          z ω' = ((P.p ω' / mass P t.castSucc ω : ℝ) : EReal) * ((val π ω' : ℝ) : EReal)) := by
      intro ω'
      by_cases h : ω' ∈ C P t.castSucc ω
      · obtain ⟨_, ⟨a, π, hS, hF, rfl⟩, hzv⟩ := hz ω' h
        exact ⟨a, π, fun _ => ⟨hS, hF, hzv.symm⟩⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose A Rf hA using hc
    let g : Ω → ℝ := fun b => val (Rf b) b
    let best : Ω → Ω := fun ω' => argmaxOn g (C P t.succ ω') ω'
    have hne : ∀ ω', (C P t.succ ω').Nonempty := fun ω' => ⟨ω', (mem_C P).2 (sh_refl P _ _)⟩
    have hbest_mem : ∀ ω', P.SameHistory t.succ ω' (best ω') :=
      fun ω' => (mem_C P).1 (argmaxOn_spec g ω' (hne ω')).1
    have hbest_eq : ∀ {ω1 ω2}, P.SameHistory t.succ ω1 ω2 → best ω1 = best ω2 := by
      intro ω1 ω2 h
      simp only [best]
      rw [C_eq P h]
      exact argmaxOn_congr g _ _ (hne ω2)
    have hbest_C : ∀ {ω'}, ω' ∈ C P t.castSucc ω → best ω' ∈ C P t.castSucc ω :=
      fun h => C_sub P hts h ((mem_C P).2 (hbest_mem _))
    obtain ⟨a₀, π₀, hπ₀⟩ := exists_path P t.castSucc x
    let Q : P.Policy := fun s ω'' => if s < t then π₀ s ω'' else Rf (best ω'') s ω''
    have hQ_ge : ∀ s ω'', ¬ s < t → Q s ω'' = Rf (best ω'') s ω'' :=
      fun s ω'' h => if_neg h
    -- stage `t` of a chosen continuation is constant on its class
    have hRf_t : ∀ {b ω''}, b ∈ C P t.castSucc ω → P.SameHistory t.succ b ω'' →
        Rf b t ω'' = Rf b t b := by
      intro b ω'' hb h; exact (hA b hb).2.1.1 _ h
    have hpath : ∀ ω', P.path a₀ Q ω' t.castSucc = x := by
      intro ω'
      rw [← hπ₀ ω']
      refine path_congr P _ (fun _ => rfl) fun s hs => ?_
      have : s < t := by
        rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hs
        rw [Fin.lt_def]; omega
      exact if_pos this
    -- the glued policy has the value of the chosen continuations
    have hK : ∀ ω', ω' ∈ C P t.castSucc ω → val Q ω' = g (best ω') := by
      intro ω' hω'
      set b := best ω' with hb
      have hbC : b ∈ C P t.castSucc ω := hbest_C hω'
      have hsh : P.SameHistory t.succ b ω' := sh_symm P (hbest_mem ω')
      simp only [g, val]
      congr 1
      · simp only [stg]
        rw [hQ_ge t ω' (lt_irrefl t), hxi hsh, hRf_t hbC hsh]
      · refine E_congr P (C_eq P (sh_symm P hsh)) fun ω'' hω'' => ?_
        have h2 : best ω'' = b :=
          (hbest_eq (sh_trans P (hbest_mem ω') ((mem_C P).1 hω''))).symm
        unfold tail
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hns : ¬ s < t := by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hs; rw [Fin.lt_def]; omega
        simp only [stg]
        rw [hQ_ge s ω'' hns, h2]
    have hFeas : Feas P θ t.castSucc a₀ x ω Q := by
      refine ⟨fun ω' _ => hpath ω', ?_, ?_⟩
      · intro s hs ω1 ω2 h1 h12
        have hns : ¬ s < t := by
          rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc] at hs; rw [Fin.lt_def]; omega
        have h12' : P.SameHistory t.succ ω1 ω2 :=
          sh_mono P (by rw [Fin.le_def] at hs ⊢; simp at hs ⊢; omega) h12
        rw [hQ_ge s ω1 hns, hQ_ge s ω2 hns, ← hbest_eq h12']
        have hbC : best ω1 ∈ C P t.castSucc ω := hbest_C ((mem_C P).2 h1)
        have hb1 : P.SameHistory t.succ (best ω1) ω1 := sh_symm P (hbest_mem ω1)
        rcases eq_or_lt_of_le hs with hst | hst
        · have : s = t := (Fin.castSucc_injective _ hst).symm
          subst this
          rw [hRf_t hbC hb1, hRf_t hbC (sh_trans P hb1 h12')]
        · refine (hA _ hbC).2.1.2.1 s ?_ ω1 ω2 hb1 h12
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc] at hst; omega
      · intro s hs ω' h1
        have hns : ¬ s < t := by
          rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc] at hs; rw [Fin.lt_def]; omega
        have hbC : best ω' ∈ C P t.castSucc ω := hbest_C ((mem_C P).2 h1)
        have hb1 : P.SameHistory t.succ (best ω') ω' := sh_symm P (hbest_mem ω')
        rw [hQ_ge s ω' hns]
        rcases eq_or_lt_of_le hs with hst | hst
        · have : s = t := (Fin.castSucc_injective _ hst).symm
          subst this
          rw [hpath ω', hRf_t hbC hb1]
          have h := (hA _ hbC).1
          unfold StepOK at h ⊢
          rwa [hxi hb1] at h
        · have hlt : t < s := by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc] at hst; rw [Fin.lt_def]; omega
          have hle : t.succ ≤ s.castSucc := by
            rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hlt; omega
          rw [path_congr P (a' := A (best ω')) (π' := Rf (best ω')) (ω' := ω') s.castSucc
            (fun h0 => absurd h0 (by rw [Fin.ext_iff, Fin.val_castSucc]; simp; omega))
            (fun r hr => by
              have : ¬ r < t := by
                rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hr
                rw [Fin.lt_def] at hlt ⊢; omega
              exact hQ_ge r ω' this)]
          exact (hA _ hbC).2.1.2.2 s hle ω' hb1
    refine le_sSup_of_le ⟨a₀, Q, hFeas, rfl⟩ ?_
    rw [← hEval, coe_E]
    refine Finset.sum_le_sum fun ω' hω' => ?_
    rw [(hA ω' hω').2.2]
    refine mul_le_mul_of_nonneg_left ?_ (by
      exact_mod_cast (div_pos (P.hp_pos ω') (mass_pos P _ ω)).le)
    rw [hK ω' hω', EReal.coe_le_coe_iff]
    exact (argmaxOn_spec g ω' (hne ω')).2 ω' ((mem_C P).2 (sh_refl P _ _))
  · -- every feasible policy is bounded by the recursion
    rintro _ ⟨a, π, hF, rfl⟩
    rw [← hEval, coe_E]
    refine Finset.sum_le_sum fun ω' hω' => ?_
    have h1 : P.SameHistory t.castSucc ω ω' := (mem_C P).1 hω'
    refine le_sSup (s := (fun v => ((P.p ω' / mass P t.castSucc ω : ℝ) : EReal) * v) '' V ω')
      ⟨_, ⟨a, π, ?_, ?_, rfl⟩, rfl⟩
    · have h := hF.2.2 t le_rfl ω' h1
      rwa [hF.1 ω' h1] at h
    · refine ⟨fun ω'' h2 => ?_, fun s hs ω1 ω2 h2 h3 => ?_, fun s hs ω'' h2 => ?_⟩
      · rw [path_succ]
        exact (hF.2.1 t le_rfl ω' ω'' h1 h2).symm
      · exact hF.2.1 s (le_trans hts hs) ω1 ω2 (sh_trans P h1 (sh_mono P hts h2)) h3
      · exact hF.2.2 s (le_trans hts hs) ω'' (sh_trans P h1 (sh_mono P hts h2))

theorem claim (θ : ℝ) (i : Fin (T + 1)) :
    ∀ x ω, P.postValue θ i x ω = sSup (Vals P θ i x ω) := by
  induction i using Fin.reverseInduction with
  | last => exact claim_last P θ
  | cast t ih => exact claim_step P θ t ih

lemma E_zero_tail (θ : ℝ) (π : P.Policy) (ω : Ω) :
    E P 0 (tail P θ 0 π) ω = P.objective θ π := by
  have hC : C P 0 ω = Finset.univ := by
    ext x; simp [mem_C, sh_zero]
  have hm : mass P 0 ω = 1 := by rw [mass, hC, P.hp_sum]
  simp only [E, hm, hC, div_one, MSLP.objective, tail, stg, Fin.zero_le, Finset.filter_true]

end EnvelopeMSLP.Display8Aux

open EnvelopeMSLP EnvelopeMSLP.Display8Aux in
theorem solution {T : ℕ} {Ω : Type*} [Fintype Ω] (P : MSLP T Ω) (θ : ℝ) (ω : Ω) :
    P.value θ = P.postValue θ 0 P.x0 ω := by
  rw [claim P θ 0 P.x0 ω, MSLP.value]
  congr 1
  ext v
  constructor
  · rintro ⟨π, ⟨hNA, hW⟩, rfl⟩
    refine ⟨P.x0, π, ⟨fun _ _ => rfl, fun t _ ω1 ω2 _ h => hNA t ω1 ω2 h,
      fun t _ ω' _ => hW t ω'⟩, ?_⟩
    rw [E_zero_tail]
  · rintro ⟨a, π, hF, rfl⟩
    have ha : a = P.x0 := hF.1 ω (sh_refl P 0 ω)
    subst ha
    refine ⟨π, ⟨fun t ω1 ω2 h => hF.2.1 t (Fin.zero_le _) ω1 ω2 (sh_zero P _ _) h,
      fun t ω' => hF.2.2 t (Fin.zero_le _) ω' (sh_zero P _ _)⟩, ?_⟩
    rw [E_zero_tail]
