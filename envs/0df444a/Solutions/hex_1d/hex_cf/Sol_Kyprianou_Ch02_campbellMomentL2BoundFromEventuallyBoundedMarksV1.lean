-- Prove2me | solution 1 for Kyprianou.Ch02.campbellMomentL2BoundFromEventuallyBoundedMarksV1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T13:52:19.071763+00:00
-- url     : https://prove2.me/submissions/25d6fdad-1608-4c72-999b-485bf091f526

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (B : Set ℝ) (hfinite : ν B < ⊤)
    (f : ℕ → SimpleFunc ℝ ℝ) (X : ℕ → Ω → ℝ)
    (hrawL2 : ∀ n, MemLp (X n) 2 P)
    (hmark : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ n in Filter.atTop,
      eLpNorm (fun x : ℝ => (f n) x) 2 (ν.restrict B) ≤ C)
    (t : ℝ≥0)
    (hCampbell : ∀ n,
      (∫ ω, (X n ω) ^ 2 ∂P) =
        (t : ℝ) * (∫ x in B, ((f n) x) ^ 2 ∂ν) +
          ((t : ℝ) * (∫ x in B, (f n) x ∂ν)) ^ 2) :
    Filter.liminf (fun n => eLpNorm (X n) 2 P)
      Filter.atTop < ⊤ := by
  obtain ⟨C, hCtop, hCevent⟩ := hmark
  have hμuniv : (ν.restrict B) Set.univ = ν B := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  haveI : IsFiniteMeasure (ν.restrict B) := ⟨by rw [hμuniv]; exact hfinite⟩
  -- the squared `eLpNorm` is the `ofReal` of the integral of the square
  have key : ∀ {α : Type} [MeasurableSpace α] (G : α → ℝ) (μ : Measure α),
      AEStronglyMeasurable G μ →
      Integrable (fun x => G x ^ 2) μ →
      ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, G x ^ 2 ∂μ) := by
    intro α _ G μ _ hInt
    have hl : ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (G x)) (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [hl, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun x => sq_nonneg (G x))]
  have hpow2 : ∀ {α : Type} [MeasurableSpace α] (G : α → ℝ) (μ : Measure α),
      eLpNorm G 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂μ := by
    intro α _ G μ
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := G) (p := (2 : ℝ≥0)) (by norm_num)
    simpa using h
  have hbound : ∀ᶠ n in Filter.atTop,
      eLpNorm (X n) 2 P ≤
        ENNReal.ofReal (Real.sqrt (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2)) := by
    filter_upwards [hCevent] with n hn
    have hFmem : MemLp (fun x : ℝ => (f n) x) 2 (ν.restrict B) :=
      ⟨(f n).stronglyMeasurable.aestronglyMeasurable, lt_of_le_of_lt hn hCtop⟩
    -- bound on the second moment of `f n`
    have hJle : (∫ x in B, ((f n) x) ^ 2 ∂ν) ≤ C.toReal ^ 2 := by
      have hstep : eLpNorm (fun x : ℝ => (f n) x) 2 (ν.restrict B) ^ (2 : ℝ) ≤
          C ^ (2 : ℝ) := ENNReal.rpow_le_rpow hn (by norm_num)
      rw [hpow2] at hstep
      rw [key (fun x : ℝ => (f n) x) (ν.restrict B)
        (f n).stronglyMeasurable.aestronglyMeasurable hFmem.integrable_sq] at hstep
      rw [show C ^ (2 : ℝ) = ENNReal.ofReal (C.toReal ^ 2) by
        conv_lhs => rw [← ENNReal.ofReal_toReal hCtop.ne]
        rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        rw [Real.rpow_two]] at hstep
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hstep
    -- Cauchy-Schwarz for the first moment
    have hCS : (∫ x in B, (f n) x ∂ν) ^ 2 ≤
        (ν B).toReal * ∫ x in B, ((f n) x) ^ 2 ∂ν := by
      have hnorm : MemLp (fun x : ℝ => |(f n) x|) 2 (ν.restrict B) := by
        simpa [Real.norm_eq_abs] using hFmem.norm
      have h1mem : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (ν.restrict B) := memLp_const 1
      have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
        (μ := ν.restrict B) (p := 2) (q := 2) Real.HolderConjugate.two_two
        (f := fun x : ℝ => |(f n) x|) (g := fun _ : ℝ => (1 : ℝ))
        (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ => zero_le_one)
        (by simpa using hnorm) (by simpa using h1mem)
      have h_abs : |∫ x, (f n) x ∂(ν.restrict B)| ≤
          Real.sqrt (∫ x, (f n) x ^ 2 ∂(ν.restrict B)) * Real.sqrt (ν B).toReal := by
        calc |∫ x, (f n) x ∂(ν.restrict B)|
            ≤ ∫ x, |(f n) x| ∂(ν.restrict B) := abs_integral_le_integral_abs
          _ = ∫ x, |(f n) x| * 1 ∂(ν.restrict B) := by simp
          _ ≤ (∫ x, |(f n) x| ^ (2 : ℝ) ∂(ν.restrict B)) ^ (1 / 2) *
              (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂(ν.restrict B)) ^ (1 / 2) := hHolder
          _ = Real.sqrt (∫ x, (f n) x ^ 2 ∂(ν.restrict B)) * Real.sqrt (ν B).toReal := by
              have h1 : (∫ x, |(f n) x| ^ (2 : ℝ) ∂(ν.restrict B)) =
                  ∫ x, (f n) x ^ 2 ∂(ν.restrict B) := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
                show |(f n) x| ^ (2 : ℝ) = (f n) x ^ 2
                rw [Real.rpow_two, sq_abs]
              have h2 : (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂(ν.restrict B)) = (ν B).toReal := by
                have h2a : (∫ x, (1 : ℝ) ^ (2 : ℝ) ∂(ν.restrict B)) =
                    (ν.restrict B).real Set.univ := by
                  rw [Real.rpow_two, integral_const]
                  simp
                rw [h2a, Measure.real, hμuniv]
              rw [h1, h2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      calc (∫ x, (f n) x ∂(ν.restrict B)) ^ 2
          = |∫ x, (f n) x ∂(ν.restrict B)| ^ 2 := by rw [sq_abs]
        _ ≤ (Real.sqrt (∫ x, (f n) x ^ 2 ∂(ν.restrict B)) * Real.sqrt (ν B).toReal) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h_abs 2
        _ = (∫ x, (f n) x ^ 2 ∂(ν.restrict B)) * (ν B).toReal := by
            rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ((f n) x)),
              Real.sq_sqrt ENNReal.toReal_nonneg]
        _ = (ν B).toReal * ∫ x in B, ((f n) x) ^ 2 ∂ν := by ring
    -- combine
    have hmain : (∫ ω, (X n ω) ^ 2 ∂P) ≤
        ((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2 := by
      rw [hCampbell n]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
      have hnu0 : (0 : ℝ) ≤ (ν B).toReal := ENNReal.toReal_nonneg
      calc (t : ℝ) * (∫ x in B, ((f n) x) ^ 2 ∂ν) +
            ((t : ℝ) * (∫ x in B, (f n) x ∂ν)) ^ 2
          ≤ (t : ℝ) * C.toReal ^ 2 + ((t : ℝ) * (∫ x in B, (f n) x ∂ν)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hJle ht0
            linarith
        _ = (t : ℝ) * C.toReal ^ 2 + (t : ℝ) ^ 2 * (∫ x in B, (f n) x ∂ν) ^ 2 := by ring
        _ ≤ (t : ℝ) * C.toReal ^ 2 +
              (t : ℝ) ^ 2 * ((ν B).toReal * (∫ x in B, ((f n) x) ^ 2 ∂ν)) := by
            have h2 : (t : ℝ) ^ 2 * (∫ x in B, (f n) x ∂ν) ^ 2 ≤
                (t : ℝ) ^ 2 * ((ν B).toReal * ∫ x in B, ((f n) x) ^ 2 ∂ν) :=
              mul_le_mul_of_nonneg_left hCS (sq_nonneg (t : ℝ))
            linarith
        _ ≤ (t : ℝ) * C.toReal ^ 2 +
              (t : ℝ) ^ 2 * ((ν B).toReal * C.toReal ^ 2) := by
            have h3 : (ν B).toReal * (∫ x in B, ((f n) x) ^ 2 ∂ν) ≤
                (ν B).toReal * C.toReal ^ 2 := mul_le_mul_of_nonneg_left hJle hnu0
            have h4 : (t : ℝ) ^ 2 * ((ν B).toReal * (∫ x in B, ((f n) x) ^ 2 ∂ν)) ≤
                (t : ℝ) ^ 2 * ((ν B).toReal * C.toReal ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg (t : ℝ))
            linarith
        _ = ((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2 := by ring
    -- transfer to eLpNorm
    have hsqX : eLpNorm (X n) 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, (X n ω) ^ 2 ∂P) := by
      rw [hpow2]
      exact key (X n) P (hrawL2 n).aestronglyMeasurable (hrawL2 n).integrable_sq
    have hsqrt : (ENNReal.ofReal
        (Real.sqrt (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2))) ^ (2 : ℝ) =
        ENNReal.ofReal (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (Real.sqrt (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2)) ^ (2 : ℝ) =
          Real.sqrt (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2) ^ 2 by
        rw [Real.rpow_two]]
      rw [Real.sq_sqrt (by positivity)]
    have hfinal : eLpNorm (X n) 2 P ^ (2 : ℝ) ≤
        (ENNReal.ofReal
          (Real.sqrt (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2))) ^ (2 : ℝ) := by
      rw [hsqX, hsqrt]
      exact ENNReal.ofReal_le_ofReal hmain
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp hfinal
  have hlim : Filter.liminf (fun n => eLpNorm (X n) 2 P) Filter.atTop ≤
      ENNReal.ofReal (Real.sqrt (((t : ℝ) + (t : ℝ) ^ 2 * (ν B).toReal) * C.toReal ^ 2)) := by
    refine Filter.liminf_le_of_le ?_ ?_
    · exact ⟨⊥, Filter.Eventually.of_forall fun _ => bot_le⟩
    · intro b hb
      by_contra hbK
      push_neg at hbK
      obtain ⟨n, hn1, hn2⟩ := (hb.and hbound).exists
      exact absurd (le_trans hn1 hn2) (not_le.mpr hbK)
  exact lt_of_le_of_lt hlim ENNReal.ofReal_lt_top
