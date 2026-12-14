-- Prove2me | solution 1 for IntersubjGPT.remark_outcome_counts
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:12:39.526565+00:00
-- url     : https://prove2.me/submissions/7a24e64b-6985-43f3-bb86-69041a9b5fc5

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

open IntersubjGPT

namespace P2M_264a3db1

open IntersubjGPT

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem eff_le_one_apply {S : Set E} {a : S → ℝ} (ha : a ∈ effects S) (s : S) : a s ≤ 1 :=
  ha.2.2 s

theorem eff_nonneg_apply {S : Set E} {a : S → ℝ} (ha : a ∈ effects S) (s : S) : 0 ≤ a s :=
  ha.2.1 s

theorem eff_zero (S : Set E) : (0 : S → ℝ) ∈ effects S := by
  refine ⟨?_, le_refl _, ?_⟩
  · intro s t r θ _ _ _
    simp
  · intro s
    simp

theorem eff_sub {S : Set E} {a b : S → ℝ} (ha : a ∈ effects S) (hb : b ∈ effects S)
    (hba : b ≤ a) : a - b ∈ effects S := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t r θ h0 h1 hr
    simp only [Pi.sub_apply]
    rw [ha.1 s t r θ h0 h1 hr, hb.1 s t r θ h0 h1 hr]
    ring
  · intro s
    simp only [Pi.zero_apply, Pi.sub_apply]
    linarith [hba s]
  · intro s
    simp only [Pi.one_apply, Pi.sub_apply]
    linarith [eff_le_one_apply ha s, eff_nonneg_apply hb s]

theorem eff_one_sub {S : Set E} {a : S → ℝ} (ha : a ∈ effects S) : 1 - a ∈ effects S := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t r θ h0 h1 hr
    simp only [Pi.sub_apply, Pi.one_apply]
    rw [ha.1 s t r θ h0 h1 hr]
    ring
  · intro s
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply]
    linarith [eff_le_one_apply ha s]
  · intro s
    simp only [Pi.one_apply, Pi.sub_apply]
    linarith [eff_nonneg_apply ha s]

/-- Sharp measurements are intersubjective. -/
theorem sharp_to_intersubj {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ)
    (h : IsSharp (effects S) 1 A) : IsIntersubjective (effects S) 1 A := by
  intro B hB
  obtain ⟨⟨hBeff, hBsum⟩, hrow, hcol⟩ := hB
  have hoff : ∀ x y, x ≠ y → B (x, y) = 0 := by
    intro x y hxy
    have h1 : B (x, y) ≤ A x := by
      rw [← hrow x]
      exact Finset.single_le_sum (f := fun y' => B (x, y'))
        (fun y' _ => (hBeff (x, y')).2.1) (Finset.mem_univ y)
    have h2 : B (x, y) ≤ A y := by
      rw [← hcol y]
      exact Finset.single_le_sum (f := fun x' => B (x', y))
        (fun x' _ => (hBeff (x', y)).2.1) (Finset.mem_univ x)
    have h3 := h x y hxy (B (x, y)) (hBeff _) h1 h2
    rw [sub_self, zero_smul] at h3
    exact le_antisymm h3 (hBeff _).2.1
  have hdiag : ∑ x, B (x, x) = 1 := by
    rw [← hBsum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x]
    · intro y _ hyx
      exact hoff x y (Ne.symm hyx)
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [hdiag, one_smul]

/-- Intersubjective measurements are sharp. -/
theorem intersubj_to_sharp {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ)
    (hA : A ∈ Meas (effects S) 1 X) (h : IsIntersubjective (effects S) 1 A) :
    IsSharp (effects S) 1 A := by
  classical
  intro x x' hxx' b hb hbx hbx'
  obtain ⟨hAeff, hAsum⟩ := hA
  set e : X → ℝ := fun y => (if y = x then 1 else 0) - (if y = x' then 1 else 0) with he_def
  set C : X × X → S → ℝ := fun p => (if p.1 = p.2 then A p.1 else 0) - (e p.1 * e p.2) • b
    with hC_def
  have hesum : ∑ y, e y = 0 := by
    simp [he_def, Finset.sum_sub_distrib]
  have hex : e x = 1 := by simp [he_def, hxx']
  have hex' : e x' = -1 := by simp [he_def, Ne.symm hxx']
  have heo : ∀ y, y ≠ x → y ≠ x' → e y = 0 := by
    intro y h1 h2
    simp [he_def, h1, h2]
  have hesq : ∑ y, e y * e y = 2 := by
    have : ∀ y, e y * e y = (if y = x then 1 else 0) + (if y = x' then 1 else 0) := by
      intro y
      by_cases h1 : y = x
      · subst h1; simp [hex, hxx']
      · by_cases h2 : y = x'
        · subst h2; simp [hex', h1]
        · simp [heo y h1 h2, h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  have hrow : ∀ y, ∑ z, C (y, z) = A y := by
    intro y
    simp only [hC_def, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum, hesum,
      mul_zero, zero_smul, sub_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hcol : ∀ z, ∑ y, C (y, z) = A z := by
    intro z
    simp only [hC_def, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul, hesum,
      zero_mul, zero_smul, sub_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hCeff : ∀ p, C p ∈ effects S := by
    rintro ⟨y, z⟩
    simp only [hC_def]
    by_cases hyz : y = z
    · subst hyz
      rw [if_pos rfl]
      by_cases h1 : y = x
      · subst h1
        rw [hex, one_mul, one_smul]
        exact eff_sub (hAeff _) hb hbx
      · by_cases h2 : y = x'
        · subst h2
          rw [hex', neg_one_mul, neg_neg, one_smul]
          exact eff_sub (hAeff _) hb hbx'
        · rw [heo y h1 h2, zero_mul, zero_smul, sub_zero]
          exact hAeff _
    · rw [if_neg hyz]
      by_cases h1 : y = x
      · subst h1
        by_cases h2 : z = x'
        · subst h2
          rw [hex, hex', mul_neg_one, neg_smul, one_smul, zero_sub, neg_neg]
          exact hb
        · rw [heo z (Ne.symm hyz) h2, mul_zero, zero_smul, sub_zero]
          exact eff_zero S
      · by_cases h2 : y = x'
        · subst h2
          by_cases h3 : z = x
          · subst h3
            rw [hex, hex', neg_one_mul, neg_smul, one_smul, zero_sub, neg_neg]
            exact hb
          · rw [heo z h3 (Ne.symm hyz), mul_zero, zero_smul, sub_zero]
            exact eff_zero S
        · rw [heo y h1 h2, zero_mul, zero_smul, sub_zero]
          exact eff_zero S
  have hCsum : ∑ p, C p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hrow]
    exact hAsum
  have hJM : C ∈ JM (effects S) 1 A A := ⟨⟨hCeff, hCsum⟩, hrow, hcol⟩
  have key := h C hJM
  have hdiag : ∑ y, C (y, y) = 1 - (2 : ℝ) • b := by
    simp only [hC_def, if_true, Finset.sum_sub_distrib, ← Finset.sum_smul, hesq, hAsum]
  rw [hdiag, one_smul] at key
  intro s
  have hs := key s
  simp only [Pi.one_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs
  simp only [sub_self, zero_smul, Pi.zero_apply]
  linarith

theorem completely_to_intersubj {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ)
    (hA : A ∈ Meas (effects S) 1 X) (h : IsCompletelyIntersubjective (effects S) 1 A) :
    IsIntersubjective (effects S) 1 A := by
  classical
  set e := Fintype.equivFin X with he
  set B : Fin (Fintype.card X) → S → ℝ := fun i => A (e.symm i) with hB_def
  have hBm : B ∈ Meas (effects S) 1 (Fin (Fintype.card X)) := by
    refine ⟨fun i => hA.1 _, ?_⟩
    rw [← hA.2]
    exact Equiv.sum_comp e.symm A
  have hcg : IsCoarseGraining A B := by
    refine ⟨e, fun i => ?_⟩
    have hf : Finset.univ.filter (fun x => e x = i) = {e.symm i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        rw [← hx, Equiv.symm_apply_apply]
      · intro hx
        rw [hx, Equiv.apply_symm_apply]
    rw [hf, Finset.sum_singleton]
  have hBs := intersubj_to_sharp B hBm (h _ B hBm hcg)
  apply sharp_to_intersubj
  intro x x' hxx' b hb hbx hbx'
  have h1 : B (e x) = A x := by simp [hB_def]
  have h2 : B (e x') = A x' := by simp [hB_def]
  exact hBs (e x) (e x') (e.injective.ne hxx') b hb (h1 ▸ hbx) (h2 ▸ hbx')

theorem completely_to_elementwise {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ)
    (hA : A ∈ Meas (effects S) 1 X) (h : IsCompletelyIntersubjective (effects S) 1 A) :
    IsElementwiseSharp (effects S) 1 A := by
  classical
  intro x
  set B : Fin 2 → S → ℝ := ![A x, 1 - A x] with hB_def
  have hBm : B ∈ Meas (effects S) 1 (Fin 2) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact hA.1 x
      · exact eff_one_sub (hA.1 x)
    · simp [hB_def, Fin.sum_univ_two]
  have hcg : IsCoarseGraining A B := by
    refine ⟨fun y => if y = x then 0 else 1, ?_⟩
    have hf0 : Finset.univ.filter (fun y => (if y = x then (0 : Fin 2) else 1) = 0) = {x} := by
      ext y
      by_cases hy : y = x <;> simp [hy]
    have hf1 : Finset.univ.filter (fun y => (if y = x then (0 : Fin 2) else 1) = 1) =
        Finset.univ.erase x := by
      ext y
      by_cases hy : y = x <;> simp [hy]
    intro i
    fin_cases i
    · show ∑ y ∈ Finset.univ.filter (fun y => (if y = x then (0 : Fin 2) else 1) = 0), A y = B 0
      rw [hf0, Finset.sum_singleton]
      rfl
    · show ∑ y ∈ Finset.univ.filter (fun y => (if y = x then (0 : Fin 2) else 1) = 1), A y = B 1
      rw [hf1, Finset.sum_erase_eq_sub (Finset.mem_univ x), hA.2]
      rfl
  exact intersubj_to_sharp B hBm (h _ B hBm hcg)

theorem sum_le_one_sub {S : Set E} {X : Type*} [Fintype X] [DecidableEq X] (A : X → S → ℝ)
    (hA : A ∈ Meas (effects S) 1 X) (a : X) (Q : Finset X) (ha : a ∉ Q) :
    ∑ x ∈ Q, A x ≤ 1 - A a := by
  have hsub : Q ⊆ Finset.univ.erase a := fun x hx =>
    Finset.mem_erase.2 ⟨fun h => ha (h ▸ hx), Finset.mem_univ _⟩
  calc ∑ x ∈ Q, A x ≤ ∑ x ∈ Finset.univ.erase a, A x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => (hA.1 x).2.1)
    _ = 1 - A a := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hA.2]

/-- The fibres of two distinct points of a coarse-graining: either one is empty, or we get
the two fibres as disjoint nonempty finsets. -/
theorem coarse_sharp_card2 {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ)
    (hcard : Fintype.card X ≤ 2) (hs : IsSharp (effects S) 1 A)
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : Y → S → ℝ) (hcg : IsCoarseGraining A B) :
    IsSharp (effects S) 1 B := by
  classical
  obtain ⟨π, hπ⟩ := hcg
  intro y y' hyy' b hb hby hby'
  rw [sub_self, zero_smul]
  set P := Finset.univ.filter (fun x => π x = y) with hP
  set Q := Finset.univ.filter (fun x => π x = y') with hQ
  have hBy : B y = ∑ x ∈ P, A x := (hπ y).symm
  have hBy' : B y' = ∑ x ∈ Q, A x := (hπ y').symm
  by_cases hPe : P = ∅
  · rw [hBy, hPe, Finset.sum_empty] at hby
    exact hby
  by_cases hQe : Q = ∅
  · rw [hBy', hQe, Finset.sum_empty] at hby'
    exact hby'
  have hPc : 1 ≤ P.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hPe)
  have hQc : 1 ≤ Q.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hQe)
  have hdisj : Disjoint P Q :=
    Finset.disjoint_filter.2 (fun x _ h1 h2 => hyy' (h1.symm.trans h2))
  have hsum : P.card + Q.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show P.card = 1 by omega)
  obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 (show Q.card = 1 by omega)
  have haa' : a ≠ a' := by
    intro h
    subst h
    have : a ∈ P ∩ Q := by rw [ha, ha']; simp
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj] at this
    simp at this
  rw [hBy, ha, Finset.sum_singleton] at hby
  rw [hBy', ha', Finset.sum_singleton] at hby'
  have := hs a a' haa' b hb hby hby'
  rwa [sub_self, zero_smul] at this

theorem elementwise_apply {S : Set E} {X : Type*} (A : X → S → ℝ)
    (hs : IsElementwiseSharp (effects S) 1 A) (a : X) (b : S → ℝ) (hb : b ∈ effects S)
    (h1 : b ≤ A a) (h2 : b ≤ 1 - A a) : b ≤ 0 := by
  have := hs a 0 1 (by decide) b hb h1 h2
  rwa [sub_self, zero_smul] at this

theorem coarse_sharp_card3 {S : Set E} {X : Type*} [Fintype X] (A : X → S → ℝ)
    (hA : A ∈ Meas (effects S) 1 X)
    (hcard : Fintype.card X ≤ 3) (hs : IsElementwiseSharp (effects S) 1 A)
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : Y → S → ℝ) (hcg : IsCoarseGraining A B) :
    IsSharp (effects S) 1 B := by
  classical
  obtain ⟨π, hπ⟩ := hcg
  intro y y' hyy' b hb hby hby'
  rw [sub_self, zero_smul]
  set P := Finset.univ.filter (fun x => π x = y) with hP
  set Q := Finset.univ.filter (fun x => π x = y') with hQ
  have hBy : B y = ∑ x ∈ P, A x := (hπ y).symm
  have hBy' : B y' = ∑ x ∈ Q, A x := (hπ y').symm
  by_cases hPe : P = ∅
  · rw [hBy, hPe, Finset.sum_empty] at hby
    exact hby
  by_cases hQe : Q = ∅
  · rw [hBy', hQe, Finset.sum_empty] at hby'
    exact hby'
  have hPc : 1 ≤ P.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hPe)
  have hQc : 1 ≤ Q.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hQe)
  have hdisj : Disjoint P Q :=
    Finset.disjoint_filter.2 (fun x _ h1 h2 => hyy' (h1.symm.trans h2))
  have hsum : P.card + Q.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans hcard
  have hcases : P.card = 1 ∨ Q.card = 1 := by omega
  rcases hcases with hP1 | hQ1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hP1
    have haQ : a ∉ Q := by
      intro haQ
      have : a ∈ P := by rw [ha]; exact Finset.mem_singleton_self a
      exact Finset.disjoint_left.1 hdisj this haQ
    rw [hBy, ha, Finset.sum_singleton] at hby
    have h2 : b ≤ 1 - A a := hby'.trans (hBy' ▸ sum_le_one_sub A hA a Q haQ)
    exact elementwise_apply A hs a b hb hby h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hQ1
    have haP : a ∉ P := by
      intro haP
      have : a ∈ Q := by rw [ha]; exact Finset.mem_singleton_self a
      exact Finset.disjoint_left.1 hdisj haP this
    rw [hBy', ha, Finset.sum_singleton] at hby'
    have h2 : b ≤ 1 - A a := hby.trans (hBy ▸ sum_le_one_sub A hA a P haP)
    exact elementwise_apply A hs a b hb hby' h2

end P2M_264a3db1

open P2M_264a3db1 in
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) :
    (Fintype.card X ≤ 2 →
        (IsIntersubjective (effects Sys.S) 1 A ↔ IsCompletelyIntersubjective (effects Sys.S) 1 A)) ∧
      (Fintype.card X ≤ 3 →
        (IsElementwiseSharp (effects Sys.S) 1 A ↔ IsCompletelyIntersubjective (effects Sys.S) 1 A)) := by
  refine ⟨fun hcard => ⟨fun h => ?_, fun h => completely_to_intersubj A hA h⟩,
    fun hcard => ⟨fun h => ?_, fun h => completely_to_elementwise A hA h⟩⟩
  · have hs := intersubj_to_sharp A hA h
    intro Y _ _ B _ hcg
    exact sharp_to_intersubj B (coarse_sharp_card2 A hcard hs B hcg)
  · intro Y _ _ B _ hcg
    exact sharp_to_intersubj B (coarse_sharp_card3 A hA hcard h B hcg)
