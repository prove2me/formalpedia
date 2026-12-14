-- Prove2me | solution 1 for IntersubjGPT.general_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:57:45.098024+00:00
-- url     : https://prove2.me/submissions/708bef98-7a4b-496b-828d-8f89de5d22de

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

open IntersubjGPT

namespace P2M_04b49736

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

lemma aff_add {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f + g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.add_apply]
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

lemma aff_sub {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f - g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.sub_apply]
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

lemma aff_smul (c : ℝ) {f : S → ℝ} (hf : IsAffineOn S f) : IsAffineOn S (c • f) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf s t r θ h0 h1 hr]; ring

lemma aff_zero : IsAffineOn S (0 : S → ℝ) := by
  intro s t r θ _ _ _
  simp

lemma aff_one : IsAffineOn S (1 : S → ℝ) := by
  intro s t r θ _ _ _
  simp

lemma aff_sum {ι : Type*} (s : Finset ι) (f : ι → S → ℝ) (hf : ∀ i ∈ s, IsAffineOn S (f i)) :
    IsAffineOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aff_zero (S := S))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aff_add (hf a (mem_insert_self _ _)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma eff_mk {f : S → ℝ} (h1 : IsAffineOn S f) (h2 : ∀ s, 0 ≤ f s) (h3 : ∀ s, f s ≤ 1) :
    f ∈ effects S :=
  ⟨h1, fun s => h2 s, fun s => h3 s⟩

lemma eff_nonneg {f : S → ℝ} (h : f ∈ effects S) (s : S) : 0 ≤ f s := h.2.1 s

lemma eff_le_one {f : S → ℝ} (h : f ∈ effects S) (s : S) : f s ≤ 1 := h.2.2 s

lemma eff_zero : (0 : S → ℝ) ∈ effects S :=
  eff_mk aff_zero (fun _ => le_rfl) (fun _ => zero_le_one)

lemma eff_sub {a b : S → ℝ} (ha : a ∈ effects S) (hb : b ∈ effects S) (hba : b ≤ a) :
    a - b ∈ effects S :=
  eff_mk (aff_sub ha.1 hb.1) (fun s => by simp only [Pi.sub_apply]; linarith [hba s])
    (fun s => by simp only [Pi.sub_apply]; linarith [eff_le_one ha s, eff_nonneg hb s])

lemma eff_one_sub {a : S → ℝ} (ha : a ∈ effects S) : 1 - a ∈ effects S :=
  eff_mk (aff_sub aff_one ha.1)
    (fun s => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [eff_le_one ha s])
    (fun s => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [eff_nonneg ha s])

lemma eff_convex {a b : S → ℝ} (ha : a ∈ effects S) (hb : b ∈ effects S) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • a + (1 - t) • b ∈ effects S :=
  eff_mk (aff_add (aff_smul t ha.1) (aff_smul (1 - t) hb.1))
    (fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ht0 (eff_nonneg ha s), mul_nonneg (sub_nonneg.mpr ht1) (eff_nonneg hb s)])
    (fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (eff_le_one ha s)),
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (eff_le_one hb s))])

section Meas

variable {X : Type*} [Fintype X]

lemma meas_sum_apply {A : X → S → ℝ} (hA : A ∈ Meas (effects S) 1 X) (s : S) :
    ∑ x, A x s = 1 := by
  have := congrFun hA.2 s
  simpa [Finset.sum_apply] using this

lemma meas_pair {A : X → S → ℝ} (hA : A ∈ Meas (effects S) 1 X) {x y : X} (hxy : x ≠ y)
    (s : S) : A x s + A y s ≤ 1 := by
  classical
  have h1 : ∑ i ∈ ({x, y} : Finset X), A i s = A x s + A y s := Finset.sum_pair hxy
  rw [← meas_sum_apply hA s, ← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => eff_nonneg (hA.1 i) s)

lemma jm_le_left {Y : Type*} [Fintype Y] {A : X → S → ℝ} {B : Y → S → ℝ} {C : X × Y → S → ℝ}
    (hC : C ∈ JM (effects S) 1 A B) (x : X) (y : Y) : C (x, y) ≤ A x := by
  rw [← hC.2.1 x]
  exact Finset.single_le_sum (f := fun y' => C (x, y')) (fun i _ => (hC.1.1 (x, i)).2.1)
    (Finset.mem_univ y)

lemma jm_le_right {Y : Type*} [Fintype Y] {A : X → S → ℝ} {B : Y → S → ℝ} {C : X × Y → S → ℝ}
    (hC : C ∈ JM (effects S) 1 A B) (x : X) (y : Y) : C (x, y) ≤ B y := by
  rw [← hC.2.2 y]
  exact Finset.single_le_sum (f := fun x' => C (x', y)) (fun i _ => (hC.1.1 (i, y)).2.1)
    (Finset.mem_univ x)

/-- α-sharp implies `(1 - (n² - n)(1 - α))`-intersubjective. -/
theorem sharp_to_intersubj (A : X → S → ℝ) (α : ℝ)
    (h : IsAlphaSharp (effects S) 1 α A) :
    IsAlphaIntersubjective (effects S) 1
      (1 - ((Fintype.card X : ℝ) ^ 2 - (Fintype.card X : ℝ)) * (1 - α)) A := by
  classical
  intro B hB
  have hoff : ∀ x y, x ≠ y → ∀ s, B (x, y) s ≤ 1 - α := by
    intro x y hxy s
    have := h x y hxy (B (x, y)) (hB.1.1 (x, y)) (jm_le_left hB x y) (jm_le_right hB x y) s
    simpa using this
  intro s
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply]
  have hrow : ∀ x, ∑ y, B (x, y) s = B (x, x) s + ∑ y, (if y = x then 0 else B (x, y) s) := by
    intro x
    have : ∀ y, B (x, y) s = (if y = x then B (x, y) s else 0) + (if y = x then 0 else B (x, y) s) := by
      intro y; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hcnt : ∀ x : X, ∑ y : X, (if y = x then (0:ℝ) else (1 - α)) =
      ((Fintype.card X : ℝ) - 1) * (1 - α) := by
    intro x
    have : ∀ y : X, (if y = x then (0:ℝ) else (1 - α)) = (1 - α) - (if y = x then (1 - α) else 0) := by
      intro y; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [Finset.card_univ]; ring
  have htot : ∑ x, ∑ y, B (x, y) s = 1 := by
    have h1 := congrFun hB.1.2 s
    simp only [Finset.sum_apply, Pi.one_apply] at h1
    rw [← h1, Fintype.sum_prod_type]
  have hoffsum : ∀ x, ∑ y, (if y = x then 0 else B (x, y) s) ≤
      ((Fintype.card X : ℝ) - 1) * (1 - α) := by
    intro x
    rw [← hcnt x]
    apply Finset.sum_le_sum
    intro y _
    split_ifs with hyx
    · exact le_rfl
    · exact hoff x y (Ne.symm hyx) s
  have hdiag : ∑ x, B (x, x) s = 1 - ∑ x, ∑ y, (if y = x then 0 else B (x, y) s) := by
    rw [← htot, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hrow x]; ring
  rw [hdiag]
  have := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) => hoffsum x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith [this]

/-- The "swap" joint measurement used to show that α-intersubjectivity implies sharpness. -/
noncomputable def swapJM [DecidableEq X] (A : X → S → ℝ) (b : S → ℝ) (x x' : X) :
    X × X → S → ℝ := fun p =>
  (if p.1 = p.2 then A p.1 else 0)
    - (if p.1 = x ∧ p.2 = x then b else 0)
    - (if p.1 = x' ∧ p.2 = x' then b else 0)
    + (if p.1 = x ∧ p.2 = x' then b else 0)
    + (if p.1 = x' ∧ p.2 = x then b else 0)

/-- α-intersubjective implies `(1 + α)/2`-sharp. -/
theorem intersubj_to_sharp (A : X → S → ℝ) (hA : A ∈ Meas (effects S) 1 X) (α : ℝ)
    (h : IsAlphaIntersubjective (effects S) 1 α A) :
    IsAlphaSharp (effects S) 1 ((1 + α) / 2) A := by
  classical
  intro x x' hxx' b hb hbx hbx'
  have hrow : ∀ y, ∑ z, swapJM A b x x' (y, z) = A y := by
    intro y
    simp only [swapJM]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    by_cases hy : y = x
    · subst hy
      simp [hxx']
    · by_cases hy' : y = x'
      · subst hy'
        simp [hy]
      · simp [hy, hy']
  have hcol : ∀ z, ∑ y, swapJM A b x x' (y, z) = A z := by
    intro z
    simp only [swapJM]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    by_cases hz : z = x
    · subst hz
      simp [hxx']
    · by_cases hz' : z = x'
      · subst hz'
        simp [hz]
      · simp [hz, hz']
  have heff : ∀ p, swapJM A b x x' p ∈ effects S := by
    rintro ⟨y, z⟩
    by_cases hyz : y = z
    · subst hyz
      by_cases hyx : y = x
      · subst hyx
        have : swapJM A b y x' (y, y) = A y - b := by simp [swapJM, hxx']
        rw [this]; exact eff_sub (hA.1 y) hb hbx
      · by_cases hyx' : y = x'
        · subst hyx'
          have : swapJM A b x y (y, y) = A y - b := by simp [swapJM, hyx]
          rw [this]; exact eff_sub (hA.1 y) hb hbx'
        · have : swapJM A b x x' (y, y) = A y := by simp [swapJM, hyx, hyx']
          rw [this]; exact hA.1 y
    · by_cases h1 : y = x ∧ z = x'
      · obtain ⟨rfl, rfl⟩ := h1
        have : swapJM A b y z (y, z) = b := by simp [swapJM, hyz, Ne.symm hyz]
        rw [this]; exact hb
      · by_cases h2 : y = x' ∧ z = x
        · obtain ⟨rfl, rfl⟩ := h2
          have : swapJM A b z y (y, z) = b := by simp [swapJM, hyz, hxx']
          rw [this]; exact hb
        · have : swapJM A b x x' (y, z) = 0 := by
            simp only [swapJM, if_neg hyz, if_neg h1, if_neg h2]
            have h3 : ¬ (y = x ∧ z = x) := fun ⟨h4, h5⟩ => hyz (h4.trans h5.symm)
            have h4 : ¬ (y = x' ∧ z = x') := fun ⟨h4, h5⟩ => hyz (h4.trans h5.symm)
            simp [h3, h4]
          rw [this]; exact eff_zero
  have hJM : swapJM A b x x' ∈ JM (effects S) 1 A A := by
    refine ⟨⟨heff, ?_⟩, hrow, hcol⟩
    rw [Fintype.sum_prod_type]
    simp only [hrow]
    exact hA.2
  have hd := h _ hJM
  have hdiag : ∑ y, swapJM A b x x' (y, y) = (∑ y, A y) - b - b := by
    simp only [swapJM]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    simp [ite_and, hxx', Ne.symm hxx']
  rw [hdiag, hA.2] at hd
  intro s
  have := hd s
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply] at this ⊢
  linarith


/-- Completely intersubjective implies elementwise sharp. -/
theorem complete_to_elementwise (A : X → S → ℝ) (hA : A ∈ Meas (effects S) 1 X)
    (h : IsCompletelyIntersubjective (effects S) 1 A) : IsElementwiseSharp (effects S) 1 A := by
  classical
  intro x
  have hBmeas : (![A x, 1 - A x] : Fin 2 → S → ℝ) ∈ Meas (effects S) 1 (Fin 2) := by
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa using hA.1 x
    · simpa using eff_one_sub (hA.1 x)
    · simp [Fin.sum_univ_two]
  have e0 : ∀ x', ((if x' = x then (0 : Fin 2) else 1) = 0) ↔ x' = x := by
    intro x'; split_ifs with h <;> simp [h]
  have e1 : ∀ x', ((if x' = x then (0 : Fin 2) else 1) = 1) ↔ ¬ x' = x := by
    intro x'; split_ifs with h <;> simp [h]
  have hcg : IsCoarseGraining A (![A x, 1 - A x] : Fin 2 → S → ℝ) := by
    refine ⟨fun x' => if x' = x then 0 else 1, ?_⟩
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [Finset.sum_filter]
      simp only [e0]
      rw [Finset.sum_ite_eq']
      simp
    · rw [Finset.sum_filter]
      simp only [e1]
      have : ∀ x', (if ¬ x' = x then A x' else 0) = A x' - (if x' = x then A x' else 0) := by
        intro x'; split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun x' _ => this x'), Finset.sum_sub_distrib, Finset.sum_ite_eq',
        hA.2]
      simp
  have hint := h (Fin 2) ![A x, 1 - A x] hBmeas hcg
  have hs := intersubj_to_sharp _ hBmeas 1 hint
  have e2 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [e2] at hs
  exact hs

/-- Elementwise sharp implies intersubjective. -/
theorem elementwise_to_intersubj (A : X → S → ℝ) (hA : A ∈ Meas (effects S) 1 X)
    (h : IsElementwiseSharp (effects S) 1 A) : IsIntersubjective (effects S) 1 A := by
  have hsharp : IsAlphaSharp (effects S) 1 1 A := by
    intro x x' hxx' b hb hbx hbx'
    have hb' : b ≤ 1 - A x := by
      intro s
      have h1 := hbx' s
      have h2 := meas_pair hA hxx' s
      simp only [Pi.sub_apply, Pi.one_apply]
      linarith
    exact h x 0 1 (by decide) b hb (by simpa using hbx) (by simpa using hb')
  have := sharp_to_intersubj A 1 hsharp
  have e : (1 : ℝ) - ((Fintype.card X : ℝ) ^ 2 - (Fintype.card X : ℝ)) * (1 - 1) = 1 := by ring
  rw [e] at this
  exact this

/-- Every extreme point of `M_S(X)` is intersubjective. -/
theorem extreme_to_intersubj (A : X → S → ℝ)
    (hext : A ∈ Set.extremePoints ℝ (Meas (effects S) 1 X)) :
    IsIntersubjective (effects S) 1 A := by
  classical
  rw [mem_extremePoints_iff_left] at hext
  obtain ⟨hA, hext⟩ := hext
  have key : ∀ C ∈ JM (effects S) 1 A A, ∀ x y, x ≠ y → C (x, y) = 0 := by
    intro C hC x y hxy
    have hc0 : ∀ s, 0 ≤ C (x, y) s := fun s => eff_nonneg (hC.1.1 (x, y)) s
    have hcx := jm_le_left hC x y
    have hcy := jm_le_right hC x y
    obtain ⟨d, hd_def⟩ : ∃ d : X → S → ℝ,
        d = fun z => (if z = x then C (x, y) else 0) - (if z = y then C (x, y) else 0) :=
      ⟨_, rfl⟩
    have hdsum : ∑ z, d z = 0 := by
      rw [hd_def]
      simp [Finset.sum_sub_distrib]
    have hdx : d x = C (x, y) := by rw [hd_def]; simp [hxy]
    have hdy : d y = - C (x, y) := by rw [hd_def]; simp [Ne.symm hxy]
    have hdz : ∀ z, z ≠ x → z ≠ y → d z = 0 := by
      intro z hzx hzy; rw [hd_def]; simp [hzx, hzy]
    have hplus : A + d ∈ Meas (effects S) 1 X := by
      refine ⟨fun z => ?_, ?_⟩
      · by_cases hzx : z = x
        · subst hzx
          have : (A + d) z = A z + C (z, y) := by simp [hdx]
          rw [this]
          exact eff_mk (aff_add (hA.1 z).1 (hC.1.1 (z, y)).1)
            (fun s => by
              simp only [Pi.add_apply]; linarith [eff_nonneg (hA.1 z) s, hc0 s])
            (fun s => by
              simp only [Pi.add_apply]; linarith [meas_pair hA hxy s, hcy s])
        · by_cases hzy : z = y
          · subst hzy
            have : (A + d) z = A z - C (x, z) := by simp [hdy, sub_eq_add_neg]
            rw [this]
            exact eff_sub (hA.1 z) (hC.1.1 (x, z)) hcy
          · have : (A + d) z = A z := by simp [hdz z hzx hzy]
            rw [this]; exact hA.1 z
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, hA.2, hdsum, add_zero]
    have hminus : A - d ∈ Meas (effects S) 1 X := by
      refine ⟨fun z => ?_, ?_⟩
      · by_cases hzx : z = x
        · subst hzx
          have : (A - d) z = A z - C (z, y) := by simp [hdx]
          rw [this]
          exact eff_sub (hA.1 z) (hC.1.1 (z, y)) hcx
        · by_cases hzy : z = y
          · subst hzy
            have : (A - d) z = A z + C (x, z) := by simp [hdy]
            rw [this]
            exact eff_mk (aff_add (hA.1 z).1 (hC.1.1 (x, z)).1)
              (fun s => by
                simp only [Pi.add_apply]; linarith [eff_nonneg (hA.1 z) s, hc0 s])
              (fun s => by
                simp only [Pi.add_apply]; linarith [meas_pair hA hxy s, hcx s])
          · have : (A - d) z = A z := by simp [hdz z hzx hzy]
            rw [this]; exact hA.1 z
      · simp only [Pi.sub_apply]
        rw [Finset.sum_sub_distrib, hA.2, hdsum, sub_zero]
    have hseg : A ∈ openSegment ℝ (A + d) (A - d) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext z s
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have h1 : A + d = A := hext (A + d) hplus (A - d) hminus hseg
    have hd0 : d = 0 := add_eq_left.mp h1
    rw [← hdx, hd0]
    rfl
  unfold IsIntersubjective IsAlphaIntersubjective
  intro C hC
  have hdiag : ∀ x, C (x, x) = A x := by
    intro x
    rw [← hC.2.1 x, Finset.sum_eq_single x]
    · intro y _ hyx; exact key C hC x y (Ne.symm hyx)
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp only [hdiag, hA.2, one_smul, le_refl]

end Meas

end P2M_04b49736

open P2M_04b49736 in
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) :
    (IsCompletelyIntersubjective (effects Sys.S) 1 A → IsElementwiseSharp (effects Sys.S) 1 A) ∧
      (IsElementwiseSharp (effects Sys.S) 1 A → IsIntersubjective (effects Sys.S) 1 A) ∧
      (A ∈ Set.extremePoints ℝ (Meas (effects Sys.S) 1 X) →
        IsIntersubjective (effects Sys.S) 1 A) :=
  ⟨fun h => complete_to_elementwise A hA h, fun h => elementwise_to_intersubj A hA h,
    fun h => extreme_to_intersubj A h⟩
