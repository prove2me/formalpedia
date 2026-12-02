-- Prove2me | solution 1 for DeGiorgi.caccioppoli_weighted_of_subsolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:54.994668+00:00
-- url     : https://prove2.me/submissions/87dc7716-2396-4d1b-9446-0973585b6622

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_cd.hex_ec.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_nonneg
import Theorems.hex_a1.hex_14.Thm_DeGiorgi_deGiorgi_norm_fderivVec_eq_norm_fderiv
import Theorems.hex_da.hex_5e.Thm_DeGiorgi_deGiorgiCutoffTestWitnessWeighted_grad
import Theorems.hex_03.hex_2e.Thm_DeGiorgi_EllipticCoeff_ae_coercive_nonneg
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_c2.hex_a4.Thm_DeGiorgi_EllipticCoeff_measurable_apply
import Theorems.hex_47.hex_1d.Thm_DeGiorgi_EllipticCoeff_mulVec_sq_le
import Theorems.hex_54.hex_ae.Thm_DeGiorgi_EllipticCoeff_quadratic_upper
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_d0.hex_2d.Thm_DeGiorgi_MemW1pWitness_weakGrad_norm_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_d3.hex_a3.Thm_DeGiorgi_aestronglyMeasurable_bilinFormIntegrandOfCoeff
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_6c.hex_ca.Thm_DeGiorgi_positivePartSub_nonneg
import Theorems.hex_ed.hex_60.Thm_DeGiorgi_weakGrad_ae_eq_zero_on_zeroSet
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_9d.hex_82.Thm_P2M_DeGiorgi_EllipticCoeff___pos_6196f857ad02
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section WeightedPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_const_weakGrad
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (c : ℝ) (x : E) :
    (hu.sub_const hΩ c).weakGrad x = hu.weakGrad x := rfl
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_weakGrad
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω)
    (x : E) :
    (hu.sub hv).weakGrad x = hu.weakGrad x - hv.weakGrad x := rfl
private theorem aestronglyMeasurable_matMulE
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    {G : E → E}
    (hG : AEStronglyMeasurable G (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x => matMulE (A.a x) (G x)) (volume.restrict Ω) := by
  have hG_ofLp_cont : Continuous (fun y : E => (WithLp.ofLp y : Fin d → ℝ)) := by
    simpa using (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
  have hG_ofLp :
      AEStronglyMeasurable (fun x => (G x).ofLp) (volume.restrict Ω) :=
    hG_ofLp_cont.comp_aestronglyMeasurable hG
  have hmulVec :
      AEMeasurable (fun x => Matrix.mulVec (A.a x) (G x).ofLp) (volume.restrict Ω) := by
    refine aemeasurable_pi_lambda _ ?_
    intro i
    have hmeas_sum :
        AEMeasurable
          (∑ j : Fin d, fun x => A.a x i j * (G x).ofLp j)
          (volume.restrict Ω) := by
      refine Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun j x => A.a x i j * (G x).ofLp j) ?_
      intro j _
      have hGj : AEMeasurable (fun x => (G x).ofLp j) (volume.restrict Ω) := by
        simpa using
          (Continuous.comp_aestronglyMeasurable (continuous_apply j) hG_ofLp).aemeasurable
      exact (A.measurable_apply i j).aemeasurable.mul hGj
    convert hmeas_sum using 1
    ext x
    simp [Matrix.mulVec, dotProduct]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable
    hmulVec.aestronglyMeasurable
private lemma truncGrad_eq_on_superlevel
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x = hw_trunc.weakGrad x := by
  let w : E → ℝ := positivePartSub u k
  let hw_shift : MemW1pWitness 2 (fun x => u x - k) Ω := hu.sub_const hΩ k
  let hw_diff : MemW1pWitness 2 (fun x => u x - k - w x) Ω := hw_shift.sub hw_trunc
  have hcomp :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x i = hw_trunc.weakGrad x i := by
    intro i
    have hz := hw_diff.weakGrad_ae_eq_zero_on_zeroSet hΩ i
    filter_upwards [hz] with x hx hku
    have hfun : (u x - k - w x) = 0 := by
      have huxk : 0 ≤ u x - k := le_of_lt (sub_pos.mpr hku)
      simp [w, positivePartSub, max_eq_left huxk]
    have hgrad0 : hw_diff.weakGrad x i = 0 := hx hfun
    have hgrad0' :
        (hu.weakGrad x).ofLp i - (hw_trunc.weakGrad x).ofLp i = 0 := by
      simpa [hw_diff, hw_shift, w, MemW1pWitness.sub, MemW1pWitness.sub_const] using hgrad0
    exact sub_eq_zero.mp hgrad0'
  filter_upwards [ae_all_iff.2 hcomp] with x hx hku
  ext i
  exact hx i hku
private lemma truncGrad_zero_on_sublevel
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x = 0 := by
  let w : E → ℝ := positivePartSub u k
  have hcomp :
      ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x i = 0 := by
    intro i
    have hz := hw_trunc.weakGrad_ae_eq_zero_on_zeroSet hΩ i
    filter_upwards [hz] with x hx huk
    have hwx : w x = 0 := by
      have huxk : u x - k ≤ 0 := by linarith
      simp [w, positivePartSub, max_eq_right huxk]
    exact hx hwx
  filter_upwards [ae_all_iff.2 hcomp] with x hx huk
  ext i
  exact hx i huk
private lemma weighted_caccioppoli_pointwise_core
    {Λ η ζ Q M v : ℝ}
    (hΛ : 0 < Λ)
    (hcoeff : |M| ^ 2 ≤ Λ * Q) :
    2 * η * |v| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * Q + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
  let s := Real.sqrt (2 * Λ)
  have hs_pos : 0 < s := by
    dsimp [s]
    apply Real.sqrt_pos.2
    positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 2 * Λ := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have hyoung :
      2 * (η * |M| / s) * (s * ζ * |v|) ≤
        (η * |M| / s) ^ 2 + (s * ζ * |v|) ^ 2 := by
    nlinarith [sq_nonneg ((η * |M| / s) - (s * ζ * |v|))]
  have hcoeff' : η ^ 2 * |M| ^ 2 / (2 * Λ) ≤ (1 / 2 : ℝ) * η ^ 2 * Q := by
    have hmul :
        (η ^ 2 / (2 * Λ)) * (|M| ^ 2) ≤ (η ^ 2 / (2 * Λ)) * (Λ * Q) := by
      refine mul_le_mul_of_nonneg_left hcoeff ?_
      positivity
    have hfac : (η ^ 2 / (2 * Λ)) * (Λ * Q) = (1 / 2 : ℝ) * η ^ 2 * Q := by
      field_simp [hΛ.ne']
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul.trans_eq hfac
  have hmain :
      2 * η * |v| * ζ * |M| ≤ η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    have hconv :
        2 * (η * |M| / s) * (s * ζ * |v|) =
          2 * η * |v| * ζ * |M| := by
      field_simp [hs_ne]
    have hsq1 :
        (η * |M| / s) ^ 2 = η ^ 2 * |M| ^ 2 / (2 * Λ) := by
      rw [div_pow, hs_sq]
      field_simp [hΛ.ne']
    have hsq2 :
        (s * ζ * |v|) ^ 2 = 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq]
    rwa [hconv, hsq1, hsq2] at hyoung
  have hsum :
      η ^ 2 * |M| ^ 2 / (2 * Λ) + 2 * Λ * ζ ^ 2 * |v| ^ 2 ≤
        (1 / 2 : ℝ) * η ^ 2 * Q + 2 * Λ * ζ ^ 2 * |v| ^ 2 := by
    nlinarith [hcoeff']
  exact hmain.trans hsum
private theorem weighted_caccioppoli_absorb_core
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q M η ζ v : α → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ)
    (hcore :
      ∫ x, η x ^ 2 * Q x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ)
    (hcoeff : ∀ᵐ x ∂μ, |M x| ^ 2 ≤ Λ * Q x)
    (hleft_int : Integrable (fun x => η x ^ 2 * Q x) μ)
    (hcross_int : Integrable (fun x => 2 * η x * |v x| * ζ x * |M x|) μ)
    (hbound_int : Integrable (fun x => ζ x ^ 2 * |v x| ^ 2) μ) :
    ∫ x, η x ^ 2 * Q x ∂μ ≤ 4 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
  have hupper_pt :
      ∀ᵐ x ∂μ,
        2 * η x * |v x| * ζ x * |M x| ≤
          (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 := by
    filter_upwards [hcoeff] with x hx
    exact weighted_caccioppoli_pointwise_core hΛ hx
  have hupper_int :
      Integrable (fun x => (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) μ := by
    exact ((hleft_int.const_mul (1 / 2 : ℝ)).add (hbound_int.const_mul (2 * Λ))).congr
      (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
  have hcross_bound :
      ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ ≤
        ∫ x, (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    refine integral_mono_ae hcross_int hupper_int ?_
    exact hupper_pt
  have hsplit :
      ∫ x, (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ =
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * Q x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    have hrewrite :
        (fun x => (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2) =
          (fun x => ((1 / 2 : ℝ) * (η x ^ 2 * Q x)) + ((2 * Λ) * (ζ x ^ 2 * |v x| ^ 2))) := by
      funext x
      ring
    rw [hrewrite, integral_add (hleft_int.const_mul (1 / 2 : ℝ)) (hbound_int.const_mul (2 * Λ))]
    rw [integral_const_mul, integral_const_mul]
  have hmain :
      ∫ x, η x ^ 2 * Q x ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, η x ^ 2 * Q x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := by
    calc
      ∫ x, η x ^ 2 * Q x ∂μ ≤ ∫ x, 2 * η x * |v x| * ζ x * |M x| ∂μ := hcore
      _ ≤ ∫ x, (1 / 2 : ℝ) * η x ^ 2 * Q x + 2 * Λ * ζ x ^ 2 * |v x| ^ 2 ∂μ := hcross_bound
      _ = (1 / 2 : ℝ) * ∫ x, η x ^ 2 * Q x ∂μ + 2 * Λ * ∫ x, ζ x ^ 2 * |v x| ^ 2 ∂μ := hsplit
  linarith
end WeightedPDE
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {u η : E → ℝ} {k : ℝ}
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_admissible : MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω) :
    ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Ω, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
  let μ : Measure E := volume.restrict Ω
  let hwφ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω :=
    deGiorgiCutoffTestWitnessWeighted hΩ hw_trunc hη hC₀ hC₁ hη_bound hη_grad_bound
  let Equad : E → ℝ := bilinFormIntegrandOfCoeff A hw_trunc hw_trunc
  let leftTerm : E → ℝ := fun x => η x ^ 2 * Equad x
  let gradEtaNorm : E → ℝ := fun x => ‖fderiv ℝ η x‖
  let fluxNorm : E → ℝ := fun x => ‖matMulE (A.a x) (hw_trunc.weakGrad x)‖
  let crossAbs : E → ℝ :=
    fun x => 2 * η x * positivePartSub u k x * fluxNorm x * gradEtaNorm x
  let crossInner : E → ℝ :=
    fun x =>
      (2 * η x * positivePartSub u k x) *
        inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)
  let coreIntegrand : E → ℝ := fun x => leftTerm x + crossInner x
  have hsub_test :
      bilinFormOfCoeff A hu hwφ ≤ 0 := by
    exact hsub.2 hu (deGiorgiCutoffTestGeneral η u k) hη_admissible hwφ
      (deGiorgiCutoffTestGeneral_nonneg hη_nonneg)
  have htrunc_sq_int :
      Integrable (fun x => ‖hw_trunc.weakGrad x‖ ^ 2) μ := by
    simpa [pow_two, μ] using hw_trunc.weakGrad_norm_memLp.integrable_sq
  have hweighted_grad_sq_int :
      Integrable (fun x => η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) μ := by
    refine Integrable.mono' (htrunc_sq_int.const_mul (C₀ ^ 2)) ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          htrunc_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hη_sq_le : η x ^ 2 ≤ C₀ ^ 2 := by
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC₀] using hη_bound x)
      have hgrad_nonneg : 0 ≤ ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hterm_nonneg : 0 ≤ η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 := by positivity
      have hle :
          η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ≤
            C₀ ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hη_sq_le hgrad_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hpos_sq_int :
      Integrable (fun x => |positivePartSub u k x| ^ 2) μ := by
    simpa [pow_two, μ] using hw_trunc.memLp.integrable_sq
  have hbound_int :
      Integrable (fun x => gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2) μ := by
    refine Integrable.mono' (hpos_sq_int.const_mul (C₁ ^ 2)) ?_ ?_
    · exact
        ((((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow 2).aemeasurable).mul
          hpos_sq_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · filter_upwards with x
      have hfd_sq_le : gradEtaNorm x ^ 2 ≤ C₁ ^ 2 := by
        exact sq_le_sq.mpr (by
          simp [gradEtaNorm, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC₁, hη_grad_bound x])
      have hpos_nonneg : 0 ≤ |positivePartSub u k x| ^ 2 := by positivity
      have hterm_nonneg : 0 ≤ gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 := by positivity
      have hle :
          gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ≤
            C₁ ^ 2 * |positivePartSub u k x| ^ 2 :=
        mul_le_mul_of_nonneg_right hfd_sq_le hpos_nonneg
      simpa [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg] using hle
  have hE_nonneg :
      ∀ᵐ x ∂μ, 0 ≤ Equad x := by
    filter_upwards [A.ae_coercive_nonneg] with x hx
    simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using hx (hw_trunc.weakGrad x)
  have hleft_int :
      Integrable leftTerm μ := by
    refine Integrable.mono' (hweighted_grad_sq_int.const_mul A.Λ) ?_ ?_
    · exact
        (((hη.continuous.pow 2).aemeasurable).mul
          (aestronglyMeasurable_bilinFormIntegrandOfCoeff A hw_trunc hw_trunc).aemeasurable).aestronglyMeasurable
    · filter_upwards [A.quadratic_upper, hE_nonneg] with x hx_quad hx_nonneg
      have hη_sq_nonneg : 0 ≤ η x ^ 2 := by positivity
      have hdom :
          η x ^ 2 * Equad x ≤ η x ^ 2 * (A.Λ * ‖hw_trunc.weakGrad x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by simpa [Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using
            hx_quad (hw_trunc.weakGrad x)) hη_sq_nonneg
      have hrhs_nonneg : 0 ≤ A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) := by
        exact mul_nonneg A.Λ_nonneg (by positivity)
      have hterm_nonneg : 0 ≤ leftTerm x := by
        exact mul_nonneg hη_sq_nonneg hx_nonneg
      have hnorm_rhs :
          ‖A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)‖ =
            A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg]
      calc
        ‖leftTerm x‖ = leftTerm x := by rw [Real.norm_eq_abs, abs_of_nonneg hterm_nonneg]
        _ = η x ^ 2 * Equad x := by rfl
        _ ≤ η x ^ 2 * (A.Λ * ‖hw_trunc.weakGrad x‖ ^ 2) := hdom
        _ = A.Λ * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) := by ring
  have hcoeff :
      ∀ᵐ x ∂μ, |fluxNorm x| ^ 2 ≤ A.Λ * Equad x := by
    filter_upwards [A.mulVec_sq_le] with x hx
    simpa [fluxNorm, Equad, bilinFormIntegrandOfCoeff, real_inner_comm] using
      hx (hw_trunc.weakGrad x)
  have hcross_upper_pt :
      ∀ᵐ x ∂μ,
        crossAbs x ≤
          (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ * (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2) := by
    filter_upwards [hcoeff] with x hx
    have hx' :=
      weighted_caccioppoli_pointwise_core
        (Λ := A.Λ) (η := η x) (ζ := gradEtaNorm x) (Q := Equad x)
        (M := fluxNorm x) (v := positivePartSub u k x) A.Λ_pos hx
    simpa [crossAbs, leftTerm, gradEtaNorm, fluxNorm, Equad, abs_of_nonneg positivePartSub_nonneg,
      mul_assoc, mul_left_comm, mul_comm]
      using hx'
  have hcross_upper_int :
      Integrable
        (fun x =>
          (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ * (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2)) μ := by
    exact ((hleft_int.const_mul (1 / 2 : ℝ)).add (hbound_int.const_mul (2 * A.Λ))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hcrossAbs_int :
      Integrable crossAbs μ := by
    refine Integrable.mono' hcross_upper_int ?_ ?_
    · simpa [crossAbs, gradEtaNorm, fluxNorm, mul_assoc, mul_left_comm, mul_comm] using
        ((((hη.continuous.aestronglyMeasurable).mul
          hw_trunc.memLp.aestronglyMeasurable).mul
          ((hη.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.aestronglyMeasurable)).mul
          ((aestronglyMeasurable_matMulE A hw_trunc.weakGrad_memLp.aestronglyMeasurable).norm)).const_mul
          (2 : ℝ)
    · filter_upwards [hcross_upper_pt] with x hx
      have hcross_nonneg : 0 ≤ crossAbs x := by
        have hηx_nonneg : 0 ≤ η x := hη_nonneg x
        have hw_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
        have hflux_nonneg : 0 ≤ fluxNorm x := norm_nonneg _
        have hgrad_nonneg : 0 ≤ gradEtaNorm x := norm_nonneg _
        have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by
          nlinarith
        dsimp [crossAbs]
        exact mul_nonneg (mul_nonneg hcoeff_nonneg hflux_nonneg) hgrad_nonneg
      have hrhs_nonneg :
          0 ≤ (1 / 2 : ℝ) * leftTerm x + 2 * A.Λ * (gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2) := by
        exact le_trans hcross_nonneg hx
      simpa [Real.norm_eq_abs, abs_of_nonneg hcross_nonneg, abs_of_nonneg hrhs_nonneg] using hx
  have hcore_eq_ae :
      coreIntegrand =ᵐ[μ] bilinFormIntegrandOfCoeff A hu hwφ := by
    have hsuper := truncGrad_eq_on_superlevel hΩ hu hw_trunc
    have hsublevel := truncGrad_zero_on_sublevel hΩ hw_trunc
    filter_upwards [hsuper, hsublevel] with x hsuperx hsublevelx
    by_cases hku : k < u x
    · have hgrad_eq : hu.weakGrad x = hw_trunc.weakGrad x := hsuperx hku
      simp [coreIntegrand, leftTerm, crossInner, Equad, hwφ, bilinFormIntegrandOfCoeff,
        deGiorgiCutoffTestWitnessWeighted_grad, hgrad_eq, inner_add_right,
        inner_smul_right, real_inner_comm, mul_assoc, mul_comm]
    · have huk : u x ≤ k := not_lt.mp hku
      have htrunc_zero : hw_trunc.weakGrad x = 0 := hsublevelx huk
      have hw_zero : positivePartSub u k x = 0 := by
        simp [positivePartSub, max_eq_right (sub_nonpos.mpr huk)]
      simp [coreIntegrand, leftTerm, crossInner, Equad, hwφ, bilinFormIntegrandOfCoeff,
        deGiorgiCutoffTestWitnessWeighted_grad, htrunc_zero, hw_zero]
  have hcore_int :
      Integrable coreIntegrand μ := by
    refine (integrable_bilinFormIntegrandOfCoeff A hu hwφ).congr ?_
    exact hcore_eq_ae.symm
  have hcrossInner_int :
      Integrable crossInner μ := by
    convert hcore_int.sub hleft_int using 1
    ext x
    simp [coreIntegrand]
  have hcrossInner_abs_le :
      ∀ᵐ x ∂μ, |crossInner x| ≤ crossAbs x := by
    filter_upwards with x
    have hηx_nonneg : 0 ≤ η x := hη_nonneg x
    have hw_nonneg : 0 ≤ positivePartSub u k x := positivePartSub_nonneg
    have hinner :
        |inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)| ≤
          fluxNorm x * gradEtaNorm x := by
      have := abs_real_inner_le_norm (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)
      have hfdv := deGiorgi_norm_fderivVec_eq_norm_fderiv (η := η) (x := x)
      change
        |inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)| ≤
          ‖matMulE (A.a x) (hw_trunc.weakGrad x)‖ * ‖fderiv ℝ η x‖
      simpa [hfdv, mul_comm] using this
    have hcoeff_nonneg : 0 ≤ 2 * η x * positivePartSub u k x := by
      nlinarith
    change
      |2 * η x * positivePartSub u k x *
          inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)| ≤
        2 * η x * positivePartSub u k x * fluxNorm x * gradEtaNorm x
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    calc
      (2 * η x * positivePartSub u k x) *
          |inner ℝ (matMulE (A.a x) (hw_trunc.weakGrad x)) (deGiorgiFderivVec η x)|
          ≤ (2 * η x * positivePartSub u k x) * (fluxNorm x * gradEtaNorm x) := by
            exact mul_le_mul_of_nonneg_left hinner hcoeff_nonneg
      _ = 2 * η x * positivePartSub u k x * fluxNorm x * gradEtaNorm x := by
            ring
  have hcross_lower :
      -∫ x, crossAbs x ∂μ ≤ ∫ x, crossInner x ∂μ := by
    have hneg :
        ∫ x, (-1 : ℝ) * crossAbs x ∂μ ≤ ∫ x, crossInner x ∂μ := by
      refine integral_mono_ae (hcrossAbs_int.const_mul (-1)) hcrossInner_int ?_
      filter_upwards [hcrossInner_abs_le] with x hx
      exact show (-1 : ℝ) * crossAbs x ≤ crossInner x by
        simpa using (abs_le.mp hx).1
    simpa [integral_neg] using hneg
  have hcore_integral :
      ∫ x, leftTerm x ∂μ ≤ ∫ x, crossAbs x ∂μ := by
    have hsub_test' :
        ∫ x, coreIntegrand x ∂μ ≤ 0 := by
      calc
        ∫ x, coreIntegrand x ∂μ = bilinFormOfCoeff A hu hwφ := by
          unfold bilinFormOfCoeff
          exact integral_congr_ae hcore_eq_ae
        _ ≤ 0 := hsub_test
    have hsplit :
        ∫ x, coreIntegrand x ∂μ = ∫ x, leftTerm x ∂μ + ∫ x, crossInner x ∂μ := by
      rw [show coreIntegrand = fun x => leftTerm x + crossInner x by
            funext x; simp [coreIntegrand]]
      exact integral_add hleft_int hcrossInner_int
    linarith
  have hleft_bound :
      ∫ x, leftTerm x ∂μ ≤ 4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ := by
    have hcore_absorb :
        ∫ x, η x ^ 2 * Equad x ∂μ ≤
          4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ := by
      have hcore' :
          ∫ x, η x ^ 2 * Equad x ∂μ ≤
            ∫ x, 2 * η x * |positivePartSub u k x| * gradEtaNorm x * |fluxNorm x| ∂μ := by
        simpa [crossAbs, fluxNorm, gradEtaNorm, abs_of_nonneg positivePartSub_nonneg,
          abs_of_nonneg (norm_nonneg _), mul_assoc, mul_left_comm, mul_comm]
          using hcore_integral
      have hcross_int' :
          Integrable (fun x => 2 * η x * |positivePartSub u k x| * gradEtaNorm x * |fluxNorm x|) μ := by
        simpa [crossAbs, fluxNorm, gradEtaNorm, abs_of_nonneg positivePartSub_nonneg,
          abs_of_nonneg (norm_nonneg _), mul_assoc, mul_left_comm, mul_comm]
          using hcrossAbs_int
      exact
        weighted_caccioppoli_absorb_core
          (μ := μ) (Q := Equad) (M := fluxNorm) (η := η)
          (ζ := gradEtaNorm) (v := positivePartSub u k) (Λ := A.Λ)
          A.Λ_pos hcore' hcoeff
          (by simpa [leftTerm] using hleft_int) hcross_int' hbound_int
    simpa [leftTerm] using hcore_absorb
  have hcoercive_weighted :
      A.lam * ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤ ∫ x, leftTerm x ∂μ := by
    have hcoercive_ae :
        ∀ᵐ x ∂μ,
          A.lam * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) ≤ leftTerm x := by
      filter_upwards [A.coercive] with x hx
      have hη_sq_nonneg : 0 ≤ η x ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (hx (hw_trunc.weakGrad x)) hη_sq_nonneg
      simpa [leftTerm, Equad, bilinFormIntegrandOfCoeff, real_inner_comm,
        mul_assoc, mul_left_comm, mul_comm] using this
    have hleftSide_int :
        Integrable (fun x => A.lam * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2)) μ := by
      simpa [μ] using hweighted_grad_sq_int.const_mul A.lam
    calc
      A.lam * ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
          = ∫ x, A.lam * (η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2) ∂μ := by
              simp [μ, integral_const_mul]
      _ ≤ ∫ x, leftTerm x ∂μ := by
            exact integral_mono_ae hleftSide_int hleft_int hcoercive_ae
  have hmain :
      A.lam * ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ := by
    exact hcoercive_weighted.trans hleft_bound
  have hlam_ne : A.lam ≠ 0 := ne_of_gt A.hlam
  have hdiv :
      ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
        (4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ) / A.lam := by
    refine (le_div_iff₀ A.hlam).2 ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
  calc
    ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume
        ≤ (4 * A.Λ * ∫ x, gradEtaNorm x ^ 2 * |positivePartSub u k x| ^ 2 ∂μ) / A.lam := hdiv
    _ = 4 * ellipticityRatio A *
          ∫ x in Ω, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by
          simp [μ, ellipticityRatio, gradEtaNorm, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
end DeGiorgi
