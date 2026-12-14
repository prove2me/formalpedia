-- Prove2me | solution 1 for QMCBeyondHK.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:40.774345+00:00
-- url     : https://prove2.me/submissions/79197c4a-cc37-4dc0-bc24-1adcd565bce6

import Mathlib
import Definitions.hex_e1.hex_6c.Def_QMCBeyondHK_lowOrder

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open QMCBeyondHK

/-!
# Proposition 3.5 (error decomposition)

`err A` is linear on integrable functions and vanishes on constants.  Since
`g = cubeMean d g + lowProj d ℓ g + highProj d ℓ g` holds pointwise by the definition of `highProj`,
this gives the exact identity `err A g = err A (lowProj d ℓ g) + err A (highProj d ℓ g)`, and the
claim is `(a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2`.

The only analytic input is integrability over the cube: of `g` (it is in `L²` of a probability
measure) and of `lowProj d ℓ g` (a finite linear combination of bounded measurable Haar functions).
-/

/-- The cube `[0,1)^d` has Lebesgue measure `1`. -/
private theorem volume_cube_eq_one (d : ℕ) : volume (cube d) = 1 := by
  unfold cube
  rw [Real.volume_pi_Ico]
  simp

/-- The uniform distribution on the cube is a probability measure. -/
private theorem isProbabilityMeasure_unif (d : ℕ) : IsProbabilityMeasure (unif d) := by
  constructor
  unfold unif
  rw [Measure.restrict_apply_univ]
  exact volume_cube_eq_one d

/-- A one-dimensional Haar function is Borel measurable: it is piecewise constant on half-open
intervals. -/
private theorem measurable_haar1 (j k : ℕ) : Measurable (haar1 j k) := by
  unfold haar1
  by_cases hj : j = 0
  · simp only [hj, if_true]
    exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const
      measurable_const
  · simp only [hj, if_false]
    exact Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const
      (Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const
        measurable_const)

/-- A one-dimensional Haar function takes its values in `{-1, 0, 1}`, so `|h| ≤ 1`. -/
private theorem abs_haar1_le_one (j k : ℕ) (x : ℝ) : |haar1 j k x| ≤ 1 := by
  unfold haar1
  split_ifs <;> simp

/-- A multidimensional Haar function is measurable. -/
private theorem measurable_haar {d : ℕ} (H : HaarIdx d) : Measurable (haar H) := by
  unfold haar
  exact Finset.measurable_prod _ fun i _ => (measurable_haar1 _ _).comp (measurable_pi_apply i)

/-- A multidimensional Haar function is bounded by `1` in absolute value. -/
private theorem abs_haar_le_one {d : ℕ} (H : HaarIdx d) (x : Fin d → ℝ) : |haar H x| ≤ 1 := by
  unfold haar
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => abs_haar1_le_one _ _ _)

/-- A Haar function is integrable with respect to every finite measure. -/
private theorem integrable_haar {d : ℕ} (H : HaarIdx d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] : Integrable (haar H) μ :=
  Integrable.of_bound (measurable_haar H).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_haar_le_one H x)

/-- The low-order projection, a finite linear combination of Haar functions, is integrable with
respect to every finite measure. -/
private theorem integrable_lowProj (d ℓ : ℕ) (g : (Fin d → ℝ) → ℝ) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] : Integrable (lowProj d ℓ g) μ := by
  unfold lowProj
  exact integrable_finsetSum _ fun H _ => (integrable_haar H μ).const_mul _

/-- The mean of the high-order part is minus the mean of the low-order part: the two copies of
`cubeMean d g` cancel because the cube has measure `1`. -/
private theorem cubeMean_highProj (d ℓ : ℕ) (g : (Fin d → ℝ) → ℝ)
    (hg1 : Integrable g (unif d)) :
    cubeMean d (highProj d ℓ g) = -cubeMean d (lowProj d ℓ g) := by
  have := isProbabilityMeasure_unif d
  have hlow : Integrable (lowProj d ℓ g) (unif d) := integrable_lowProj d ℓ g (unif d)
  have hconst : Integrable (fun _ : Fin d → ℝ => cubeMean d g) (unif d) := integrable_const _
  have h1 : ∫ x, highProj d ℓ g x ∂(unif d)
      = ∫ x, (g x - cubeMean d g) ∂(unif d) - ∫ x, lowProj d ℓ g x ∂(unif d) := by
    unfold highProj
    exact integral_sub (hg1.sub hconst) hlow
  have h2 : ∫ x, (g x - cubeMean d g) ∂(unif d)
      = ∫ x, g x ∂(unif d) - ∫ _x, cubeMean d g ∂(unif d) :=
    integral_sub hg1 hconst
  have h3 : ∫ _x, cubeMean d g ∂(unif d) = cubeMean d g := by
    rw [integral_const, probReal_univ, one_smul]
  have h4 : ∫ x, g x ∂(unif d) = cubeMean d g := rfl
  have h5 : cubeMean d (highProj d ℓ g) = ∫ x, highProj d ℓ g x ∂(unif d) := rfl
  have h6 : cubeMean d (lowProj d ℓ g) = ∫ x, lowProj d ℓ g x ∂(unif d) := rfl
  rw [h5, h6, h1, h2, h3, h4]
  ring

/-- The sum of the high-order part over the sample points. -/
private theorem sum_highProj (d ℓ : ℕ) (g : (Fin d → ℝ) → ℝ) (m : ℕ)
    (A : Fin m → Fin d → ℝ) :
    ∑ t, highProj d ℓ g (A t)
      = ∑ t, g (A t) - (m : ℝ) * cubeMean d g - ∑ t, lowProj d ℓ g (A t) := by
  unfold highProj
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- The integration error splits exactly into its low-order and high-order parts. -/
private theorem err_eq_add (d ℓ : ℕ) (g : (Fin d → ℝ) → ℝ) (hg1 : Integrable g (unif d))
    (m : ℕ) (hm : 1 ≤ m) (A : Fin m → Fin d → ℝ) :
    err A g = err A (lowProj d ℓ g) + err A (highProj d ℓ g) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  unfold err
  rw [cubeMean_highProj d ℓ g hg1, sum_highProj d ℓ g m A]
  field_simp
  ring

theorem solution (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (hn : 1 ≤ n) (g : (Fin d → ℝ) → ℝ)
    (hg : Measurable g) (hg2 : MemLp g 2 (unif d)) (m : ℕ) (hm : 1 ≤ m)
    (A : Fin m → Fin d → ℝ) (hA : ∀ t, A t ∈ cube d) :
    err A g ^ 2 ≤ 2 * err A (lowProj d (ell n) g) ^ 2 + 2 * err A (highProj d (ell n) g) ^ 2 := by
  have := isProbabilityMeasure_unif d
  have hg1 : Integrable g (unif d) := hg2.integrable (by norm_num)
  rw [err_eq_add d (ell n) g hg1 m hm A]
  nlinarith [sq_nonneg (err A (lowProj d (ell n) g) - err A (highProj d (ell n) g))]
