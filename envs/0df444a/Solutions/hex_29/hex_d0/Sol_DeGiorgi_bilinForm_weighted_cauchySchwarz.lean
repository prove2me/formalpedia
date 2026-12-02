-- Prove2me | solution 1 for DeGiorgi.bilinForm_weighted_cauchySchwarz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:17:29.899648+00:00
-- url     : https://prove2.me/submissions/4835ec74-1a31-427d-9bbe-942271d14a9d

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_00.hex_46.Thm_DeGiorgi_EllipticCoeff_lam_nonneg
import Theorems.hex_47.hex_1d.Thm_DeGiorgi_EllipticCoeff_mulVec_sq_le
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
private theorem sq_le_of_le_rpow_half_mul {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ≤ a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) :
    c ^ (2 : ℕ) ≤ a * b := by
  have ha_sqrt : a ^ ((1 : ℝ) / 2) ≥ 0 := Real.rpow_nonneg ha _
  have hb_sqrt : b ^ ((1 : ℝ) / 2) ≥ 0 := Real.rpow_nonneg hb _
  have hrhs_nonneg : 0 ≤ a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) :=
    mul_nonneg ha_sqrt.le hb_sqrt.le
  have hsq : c ^ (2 : ℕ) ≤ (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) :=
    sq_le_sq' (by linarith) h
  have hexpand : (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = a * b := by
    rw [mul_pow]
    have ha2 : (a ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = a := by
      rw [← Real.rpow_natCast (a ^ ((1 : ℝ) / 2)) 2]
      rw [← Real.rpow_mul ha]
      norm_num
    have hb2 : (b ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = b := by
      rw [← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 2]
      rw [← Real.rpow_mul hb]
      norm_num
    rw [ha2, hb2]
  linarith
set_option maxHeartbeats 800000 in
/-- The norm of `matMulE (A.a x) ξ` is a.e. strongly measurable when composed with
a Sobolev weak gradient. -/
private theorem aestronglyMeasurable_norm_matMulE_weakGrad
    {Ω : Set E} {u : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) :
    AEStronglyMeasurable (fun x => ‖matMulE (A.a x) (hu.weakGrad x)‖) (volume.restrict Ω) := by
  -- ‖A∇u(x)‖² = ∑ᵢ (∑ⱼ aᵢⱼ * ∂ⱼu)², so ‖A∇u(x)‖ is measurable
  -- via ⟪A∇u, A∇u⟫ = bilinFormIntegrandOfCoeff A' hu hu for suitable A'.
  -- More directly: ‖v‖ = √(⟪v,v⟫) and the inner product is measurable.
  -- We use that A∇u is AEStronglyMeasurable component-wise.
  have hcomp : ∀ i : Fin d, AEMeasurable (fun x =>
      ∑ j : Fin d, A.a x i j * hu.weakGrad x j) (volume.restrict Ω) := by
    intro i
    have hrow_sum :
        AEMeasurable (∑ j : Fin d, fun x => A.a x i j * hu.weakGrad x j)
          (volume.restrict Ω) := by
      refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun j x => A.a x i j * hu.weakGrad x j) ?_
      intro j _
      exact (A.measurable_comp i j).aemeasurable.mul
        (hu.weakGrad_component_memLp j).aemeasurable
    convert hrow_sum using 1
    ext x
    simp
  -- The norm squared ‖A∇u(x)‖² = ∑ᵢ (component i)²
  -- First show x ↦ ‖A∇u(x)‖² is measurable
  have hscalar : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := by
    intro a b
    simpa using (RCLike.inner_apply' a b)
  have hnorm_sq_eq : ∀ x, ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2 =
      ∑ i : Fin d, (∑ j : Fin d, A.a x i j * hu.weakGrad x j) ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, matMulE_apply, Matrix.mulVec, dotProduct, hscalar]
    congr 1; ext i; ring
  have hnorm_sq_meas : AEMeasurable (fun x =>
      ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2) (volume.restrict Ω) := by
    have : (fun x => ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2) =
        (fun x => ∑ i : Fin d, (∑ j : Fin d, A.a x i j * hu.weakGrad x j) ^ 2) := by
      ext x; exact hnorm_sq_eq x
    rw [this]
    have hsum_meas :
        AEMeasurable (∑ i : Fin d, fun x =>
          (∑ j : Fin d, A.a x i j * hu.weakGrad x j) ^ 2) (volume.restrict Ω) :=
      Finset.aemeasurable_sum Finset.univ fun i _ => (hcomp i).pow_const 2
    convert hsum_meas using 1
    ext x; simp
  -- ‖v‖ = √(‖v‖²), so measurability of ‖v‖² gives measurability of ‖v‖
  have hmeas_norm : AEMeasurable (fun x => ‖matMulE (A.a x) (hu.weakGrad x)‖)
      (volume.restrict Ω) := by
    have : (fun x => ‖matMulE (A.a x) (hu.weakGrad x)‖) =
        (fun x => Real.sqrt (‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2)) := by
      ext x; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [this]
    exact hnorm_sq_meas.sqrt
  exact hmeas_norm.aestronglyMeasurable
set_option maxHeartbeats 800000 in
/-- MemLp of `|f| * ‖A∇u‖` at exponent 2, given integrability of `f² * ‖A∇u‖²`.
Extracted as a standalone helper to keep elaboration manageable. -/
private theorem memLp_abs_mul_norm_matMulE
    {Ω : Set E} {u : E → ℝ} {f : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hint : Integrable (fun x =>
        f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2) (volume.restrict Ω)) :
    MemLp (fun x => |f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖)
      2 (volume.restrict Ω) := by
  have hg_meas := hf.norm.mul (aestronglyMeasurable_norm_matMulE_weakGrad A hu)
  -- g² = f² * ‖A∇u‖² is integrable ↔ g ∈ L²
  have hint' : Integrable (fun x =>
      ‖|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖‖ ^ ENNReal.toReal 2) (volume.restrict Ω) := by
    convert hint using 1; ext x
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    have h2 : ENNReal.toReal 2 = (2 : ℝ) := by norm_num
    rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast, mul_pow, sq_abs]
  have hg_meas' : AEStronglyMeasurable (fun x => |f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖)
      (volume.restrict Ω) := by
    simpa [Real.norm_eq_abs, Pi.mul_def] using hg_meas
  exact (integrable_norm_rpow_iff hg_meas' two_ne_zero ENNReal.ofNat_ne_top).mp hint'
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    {u v : E → ℝ} {f : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_sq_int : Integrable (fun x => f x ^ 2 *
        bilinFormIntegrandOfCoeff A hu hu x) (volume.restrict Ω)) :
    (∫ x in Ω, f x * bilinFormIntegrandOfCoeff A hu hv x ∂volume) ^ 2 ≤
      (∫ x in Ω, f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x ∂volume) *
        (A.Λ * ∫ x in Ω, ‖hv.weakGrad x‖ ^ (2 : ℕ) ∂volume) := by
  let μ : Measure E := volume.restrict Ω
  -- Non-integrable case: integral = 0, so 0² = 0 ≤ RHS
  by_cases hint : Integrable (fun x => f x * bilinFormIntegrandOfCoeff A hu hv x) μ
  · -- Integrable case: use pointwise bound + Hölder
    have hpw_abs : ∀ᵐ x ∂μ, ‖f x * bilinFormIntegrandOfCoeff A hu hv x‖ ≤
        (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) * ‖hv.weakGrad x‖ := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, bilinFormIntegrandOfCoeff]
      calc |f x| * |⟪matMulE (A.a x) (hu.weakGrad x), hv.weakGrad x⟫_ℝ|
          ≤ |f x| * (‖matMulE (A.a x) (hu.weakGrad x)‖ * ‖hv.weakGrad x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ = (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) * ‖hv.weakGrad x‖ := by ring
    have hdom : ∀ᵐ x ∂μ, f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2 ≤
        A.Λ * (f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x) := by
      filter_upwards [A.mulVec_sq_le] with x hx
      have hmvs := hx (hu.weakGrad x)
      calc f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2
          ≤ f x ^ 2 * (A.Λ * ⟪hu.weakGrad x, matMulE (A.a x) (hu.weakGrad x)⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hmvs (sq_nonneg _)
        _ = A.Λ * (f x ^ 2 * ⟪hu.weakGrad x, matMulE (A.a x) (hu.weakGrad x)⟫_ℝ) := by ring
        _ = A.Λ * (f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x) := by
            rw [bilinFormIntegrandOfCoeff, real_inner_comm]
    have hg_meas : AEStronglyMeasurable (fun x => |f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) μ :=
      hf.norm.mul (aestronglyMeasurable_norm_matMulE_weakGrad A hu)
    have hfsq_normAu_int : Integrable (fun x =>
        f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2) μ := by
      refine Integrable.mono' (hf_sq_int.const_mul A.Λ) ?_ ?_
      · exact (hg_meas.mul hg_meas).congr (ae_of_all _ (fun x => by
          simp only [Pi.mul_apply]; rw [← sq_abs (f x)]; ring))
      · filter_upwards [hdom] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hx
    -- g² = f² * ‖A∇u‖² is integrable, so g ∈ L²
    have hg_memLp : MemLp (fun x => |f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖)
        (ENNReal.ofReal 2) μ := by
      rw [show (ENNReal.ofReal (2 : ℝ)) = (2 : ℕ∞) from by norm_num]
      exact memLp_abs_mul_norm_matMulE A hu hf hfsq_normAu_int
    -- h(x) = ‖∇v(x)‖
    have hh_memLp : MemLp (fun x => ‖hv.weakGrad x‖)
        (ENNReal.ofReal 2) μ := by
      rw [show (ENNReal.ofReal (2 : ℝ)) = (2 : ℕ∞) from by norm_num]
      exact hv.weakGrad_memLp.norm
    have hholder :=
      integral_mul_norm_le_Lp_mul_Lq (μ := μ)
        (f := fun x => |f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖)
        (g := fun x => ‖hv.weakGrad x‖)
        Real.HolderConjugate.two_two hg_memLp hh_memLp
    simp only [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
      Real.norm_of_nonneg (norm_nonneg _)] at hholder
    -- |∫ f*bilin| ≤ ∫ |f*bilin| ≤ ∫ g*h ≤ (∫ g²)^(1/2) * (∫ h²)^(1/2)
    -- Need: g*h integrable for integral_mono_ae
    have hgh_int : Integrable (fun x =>
        (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) * ‖hv.weakGrad x‖) μ := by
      have hh2_int : Integrable (fun x => ‖hv.weakGrad x‖ ^ (2 : ℕ)) μ := by
        have := (integrable_norm_rpow_iff
          hv.weakGrad_memLp.aestronglyMeasurable.norm two_ne_zero ENNReal.ofNat_ne_top).mpr
          hv.weakGrad_memLp.norm
        convert this using 1; ext x
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have h2 : ENNReal.toReal 2 = (2 : ℝ) := by norm_num
        rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
      refine Integrable.mono'
        ((hfsq_normAu_int.add hh2_int).div_const 2)
        (hg_meas.mul hv.weakGrad_memLp.aestronglyMeasurable.norm)
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (norm_nonneg _))]
      simp only [Pi.add_apply]
      have hg := mul_nonneg (abs_nonneg (f x)) (norm_nonneg (matMulE (A.a x) (hu.weakGrad x)))
      have hh := norm_nonneg (hv.weakGrad x)
      nlinarith [sq_nonneg (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖ - ‖hv.weakGrad x‖),
        sq_abs (f x), mul_self_nonneg (‖matMulE (A.a x) (hu.weakGrad x)‖)]
    have habs_le : |∫ x, f x * bilinFormIntegrandOfCoeff A hu hv x ∂μ| ≤
        ∫ x, (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) * ‖hv.weakGrad x‖ ∂μ := by
      calc |∫ x, f x * bilinFormIntegrandOfCoeff A hu hv x ∂μ|
          = ‖∫ x, f x * bilinFormIntegrandOfCoeff A hu hv x ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖f x * bilinFormIntegrandOfCoeff A hu hv x‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ _ := integral_mono_ae hint.norm hgh_int hpw_abs
    have hle_rpow : |∫ x, f x * bilinFormIntegrandOfCoeff A hu hv x ∂μ| ≤
        (∫ x, (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
      le_trans habs_le hholder
    have hsq : (∫ x, f x * bilinFormIntegrandOfCoeff A hu hv x ∂μ) ^ (2 : ℕ) ≤
        (∫ x, (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) ^ (2 : ℝ) ∂μ) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) := by
      have := sq_le_of_le_rpow_half_mul
        (integral_nonneg (fun x => by positivity))
        (integral_nonneg (fun x => by positivity))
        (abs_nonneg _) hle_rpow
      rwa [sq_abs] at this
    have hrpow_g : ∀ x, (|f x| * ‖matMulE (A.a x) (hu.weakGrad x)‖) ^ (2 : ℝ) =
        f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2 := by
      intro x
      rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num]
      rw [Real.rpow_natCast, Real.rpow_natCast, sq_abs]
    have hrpow_h : ∀ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) = (‖hv.weakGrad x‖ ^ (2 : ℕ) : ℝ) := by
      intro x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
    simp_rw [hrpow_g, hrpow_h] at hsq
    have hint_dom : ∫ x, f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2 ∂μ ≤
        A.Λ * ∫ x, f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x ∂μ := by
      calc ∫ x, f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2 ∂μ
          ≤ ∫ x, A.Λ * (f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x) ∂μ :=
            integral_mono_ae hfsq_normAu_int (hf_sq_int.const_mul A.Λ) hdom
        _ = A.Λ * ∫ x, f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x ∂μ :=
            integral_const_mul _ _
    -- Final assembly
    calc (∫ x, f x * bilinFormIntegrandOfCoeff A hu hv x ∂μ) ^ 2
        ≤ (∫ x, f x ^ 2 * ‖matMulE (A.a x) (hu.weakGrad x)‖ ^ 2 ∂μ) *
          (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℕ) ∂μ) := hsq
      _ ≤ (A.Λ * ∫ x, f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x ∂μ) *
          (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℕ) ∂μ) :=
          mul_le_mul_of_nonneg_right hint_dom (integral_nonneg (fun x => by positivity))
      _ = (∫ x, f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x ∂μ) *
          (A.Λ * ∫ x, ‖hv.weakGrad x‖ ^ (2 : ℕ) ∂μ) := by ring
  · -- Non-integrable case
    have hlhs : ∫ x in Ω, f x * bilinFormIntegrandOfCoeff A hu hv x = 0 :=
      integral_undef hint
    rw [hlhs]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg
      (integral_nonneg_of_ae (by
        filter_upwards [A.coercive] with x hx
        have hbilin_nonneg : 0 ≤ bilinFormIntegrandOfCoeff A hu hu x := by
          simp only [bilinFormIntegrandOfCoeff]
          rw [real_inner_comm]
          exact le_trans (mul_nonneg A.lam_nonneg (sq_nonneg _)) (hx (hu.weakGrad x))
        exact mul_nonneg (sq_nonneg _) hbilin_nonneg))
      (mul_nonneg A.Λ_nonneg (integral_nonneg (fun x => by positivity)))
end DeGiorgi
