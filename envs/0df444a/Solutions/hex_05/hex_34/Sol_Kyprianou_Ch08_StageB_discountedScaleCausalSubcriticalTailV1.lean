-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedScaleCausalSubcriticalTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:11:27.025936+00:00
-- url     : https://prove2.me/submissions/e53749d4-c655-4a67-9978-bbc8c27e5eb5

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q θ : ℝ) (hq : 0 ≤ q) (hθ : 0 < θ) (hΦ : Phi ψ q < θ) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x + q)))
    0 < d ∧ Measurable κ ∧ Integrable κ volume ∧ (∀ x, 0 ≤ κ x) ∧
      (∀ x, x ≤ 0 → κ x = 0) ∧ AntitoneOn κ (Ioi 0) ∧
      (∫ x, κ x) < 1 ∧
      (∀ b : ℝ, 0 ≤ b →
        (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * κ x) =
          1 - (ψ (θ+b) - q) / (d * (θ+b))) := by
  let j := D.triplet.levyMeasure
  let d := bvDrift (-D.triplet.drift) j
  let K := descendingJumpTail j
  let J := fun s : ℝ => ∫ y in Ioi (0 : ℝ), Real.exp (-s*y) * K y
  let κ := (Ioi (0 : ℝ)).indicator (fun x => d⁻¹ * (Real.exp (-θ*x) * (K x + q)))
  have hKn (x : ℝ) : 0 ≤ K x := ENNReal.toReal_nonneg
  have hJ0 (s : ℝ) : 0 ≤ J s := integral_nonneg (fun x => mul_nonneg (Real.exp_nonneg _) (hKn x))
  have hJint (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun x => Real.exp (-s*x) * K x) (Ioi 0) volume := by
    simpa only [j, K, neg_mul] using (sourceBVNormalizedTailV1 Ω P D hBV s hs).1
  have hψJ (s : ℝ) (hs : 0 < s) : ψ s = s * (d - J s) := by
    have hSt : ψ s = tripletLaplace (-D.triplet.drift)
        D.gaussianCoefficient D.triplet.levyMeasure s := by
      rw [(hψ s 1 hs.le zero_lt_one).2]
      change Real.log (∫ w, Real.exp (s * D.X 1 w) ∂P) / ((1 : NNReal) : ℝ) = _
      rw [(source_result81_law_positive_mgf Ω P D 1 s hs.le).2]
      simp
    have h := (sourceBVNormalizedTailV1 Ω P D hBV s hs).2
    rw [← hSt] at h
    have hh : ψ s / s = d - J s := by simpa only [j, d, J, K, neg_mul] using h
    exact ((div_eq_iff hs.ne').1 hh).trans (mul_comm _ _)
  have hDom := ((sourceUpperPassageTransformV1 Ω P D ψ hψ).1 q hq).2
  have hψgt (s : ℝ) (h : θ ≤ s) : q < ψ s :=
    (hDom s (hθ.le.trans h)).1 (hΦ.trans_le h)
  have hd : 0 < d := by
    have hpos : 0 < ψ θ := hq.trans_lt (hψgt θ le_rfl)
    rw [hψJ θ hθ] at hpos
    exact (hJ0 θ).trans_lt (sub_pos.mp (pos_of_mul_pos_right hpos hθ.le))
  have hKanti : AntitoneOn K (Ioi 0) := by
    intro x hx y hy hxy
    have hp : 0 < x := hx
    have hfin : j (Iio (-x)) < ⊤ := by
      apply lt_of_le_of_lt (measure_mono (show Iio (-x) ⊆ {z : ℝ | x ≤ |z|} by
        intro z hz
        have hh : z < -x := hz
        change x ≤ |z|
        rw [show |z| = -z from abs_of_neg (hh.trans (neg_lt_zero.mpr hp))]
        linarith))
      exact D.triplet.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top hp
    exact ENNReal.toReal_mono hfin.ne (measure_mono (Iio_subset_Iio (neg_le_neg hxy)))
  have hbase (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun x => Real.exp (-s*x) * (K x + q)) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * (K x + q)) = J s + q / s := by
    have heI : IntegrableOn (fun x : ℝ => Real.exp (-s*x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0
    have hrewrite : (fun x => Real.exp (-s*x) * (K x + q)) =
        (fun x => Real.exp (-s*x) * K x + q * Real.exp (-s*x)) := by
      funext x
      ring
    rw [hrewrite]
    refine ⟨(hJint s hs).add (heI.const_mul q), ?_⟩
    rw [integral_add (hJint s hs) (heI.const_mul q), integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
    simp only [J, mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  have hκI : Integrable κ volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 ((hbase θ hθ).1.const_mul d⁻¹)
  have hKm : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (Iio_subset_Iio (neg_le_neg hab))
  have hκM : Measurable κ :=
    (measurable_const.mul
      ((measurable_const.mul measurable_id).exp.mul (hKm.add measurable_const))).indicator
      measurableSet_Ioi
  have hκzero (x : ℝ) (hx : x ≤ 0) : κ x = 0 := indicator_of_notMem (not_lt.mpr hx) _
  have hκ0 (x : ℝ) : 0 ≤ κ x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [show κ x = d⁻¹ * (Real.exp (-θ*x) * (K x + q)) from indicator_of_mem hx _]
      exact mul_nonneg (inv_nonneg.mpr hd.le)
        (mul_nonneg (Real.exp_nonneg _) (add_nonneg (hKn _) hq))
    · rw [show κ x = 0 from indicator_of_notMem hx _]
  have hκA : AntitoneOn κ (Ioi 0) := by
    intro x hx y hy hxy
    change κ y ≤ κ x
    rw [show κ y = _ from indicator_of_mem hy _, show κ x = _ from indicator_of_mem hx _]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hθ.le)))
        (add_le_add (hKanti hx hy hxy) le_rfl) (add_nonneg (hKn y) hq) (Real.exp_nonneg _))
      (inv_nonneg.mpr hd.le)
  have hκLap (b : ℝ) (hb : 0 ≤ b) :
      (∫ x in Ioi (0 : ℝ), Real.exp (-b*x) * κ x) =
        1 - (ψ (θ+b) - q) / (d * (θ+b)) := by
    have hs : 0 < θ+b := add_pos_of_pos_of_nonneg hθ hb
    calc
      _ = d⁻¹ * (∫ x in Ioi (0 : ℝ), Real.exp (-(θ+b)*x) * (K x + q)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change Real.exp (-b*x) * κ x = d⁻¹ * (Real.exp (-(θ+b)*x) * (K x + q))
        rw [show κ x = _ from indicator_of_mem hx _,
          show -(θ+b)*x = (-b*x)+(-θ*x) by ring, Real.exp_add]
        ring
      _ = _ := by
        rw [(hbase _ hs).2, hψJ _ hs]
        field_simp [hd.ne', hs.ne'] <;> ring
  refine ⟨hd, hκM, hκI, hκ0, hκzero, hκA, ?_, hκLap⟩
  have hm := hκLap 0 le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero] at hm
  have hpos := div_pos (sub_pos.mpr (hψgt θ le_rfl)) (mul_pos hd hθ)
  have he : (Ioi (0 : ℝ)).indicator κ = κ := by
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [hx]
    · simp [κ, hx]
  rw [show (∫ x, κ x) = ∫ x in Ioi (0 : ℝ), κ x by
    rw [← integral_indicator measurableSet_Ioi, he], hm]
  linarith
