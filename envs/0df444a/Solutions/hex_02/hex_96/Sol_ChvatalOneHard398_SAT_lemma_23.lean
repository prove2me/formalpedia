-- Prove2me | solution 1 for ChvatalOneHard398.SAT.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:15:03.451749+00:00
-- url     : https://prove2.me/submissions/de061733-f0ce-44a0-8d95-ffe790c9532e

import Mathlib
import Definitions.hex_e8.hex_23.Def_ChvatalOneHard398_SAT_Geometry
import Theorems.hex_f3.hex_ab.Thm_SchwartzMap_exists_euclideanSpace_apply_eq_exp_neg_pi_mul_norm_sq
import Theorems.hex_4b.hex_f1.Thm_ZLattice_tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
import Theorems.hex_4f.hex_cf.Thm_ZLattice_summable_fourierIntegral_mul_fourierChar_dualSubmodule
import Theorems.hex_9c.hex_d7.Thm_RegevLWE_GaussConv_fourier_rhoShift
open MeasureTheory Filter Topology FourierTransform RegevLWE.GaussConv
open scoped FourierTransform SchwartzMap
set_option backward.isDefEq.respectTransparency.types false
namespace L23P
lemma inner_nondegenerate (n : ℕ) :
    (innerₗ (EuclideanSpace ℝ (Fin n))).Nondegenerate :=
  ⟨fun x hx => inner_self_eq_zero.mp (hx x), fun x hx => inner_self_eq_zero.mp (hx x)⟩
lemma inner_flip_eq (n : ℕ) :
    LinearMap.BilinForm.flip (innerₗ (EuclideanSpace ℝ (Fin n))) =
      innerₗ (EuclideanSpace ℝ (Fin n)) := by
  ext x y
  exact real_inner_comm x y
lemma exists_schwartz_rho (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∀ x : EuclideanSpace ℝ (Fin n),
      f x = (rho r x : ℂ) := by
  obtain ⟨g, hg⟩ := SchwartzMap.exists_euclideanSpace_apply_eq_exp_neg_pi_mul_norm_sq (Fin n)
  let u : ℝˣ := Units.mk0 r⁻¹ (inv_ne_zero hr.ne')
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft u
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, fun x => ?_⟩
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hg, rho]
  congr 2
  have he : e x = r⁻¹ • x := rfl
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  ring
lemma fourier_schwartz_rho {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hf : ∀ x, f x = (rho r x : ℂ))
    (w : EuclideanSpace ℝ (Fin n)) :
    VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume
      (innerₗ (EuclideanSpace ℝ (Fin n))) (⇑f) w =
      (r : ℂ) ^ n * (rho (1 / r) w : ℂ) := by
  have hfn : (⇑f : EuclideanSpace ℝ (Fin n) → ℂ) = fun x => (rhoShift r 0 x : ℂ) := by
    funext x
    rw [hf x]
    simp [rhoShift]
  have h_four := RegevLWE.GaussConv.fourier_rhoShift hr (0 : EuclideanSpace ℝ (Fin n)) w
  change VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume
    (innerₗ (EuclideanSpace ℝ (Fin n))) (fun x => (rhoShift r 0 x : ℂ)) w = _ at h_four
  rw [hfn, h_four]
  simp [inner_zero_left]
lemma rho_nonneg {n : ℕ} (w : ℝ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rho w x := by
  unfold rho; positivity
lemma poisson {n : ℕ} (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) (u : EuclideanSpace ℝ (Fin n)) :
    ((∑' k : M, rho w ((k : EuclideanSpace ℝ (Fin n)) + u) : ℝ) : ℂ) =
      (ZLattice.covolume M : ℂ)⁻¹ * ∑' y : dual M,
        ((w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n)) : ℝ) : ℂ) *
          (𝐞 (inner ℝ u (y : EuclideanSpace ℝ (Fin n))) : ℂ) ∧
    Summable (fun y : dual M => w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨f, hf⟩ := exists_schwartz_rho n hw
  have h_poisson := ZLattice.tsum_translate_eq_inv_covolume_mul_tsum_fourierIntegral
    MeasureTheory.volume (innerₗ (EuclideanSpace ℝ (Fin n))) (inner_nondegenerate n) M f u
  have h_sum := ZLattice.summable_fourierIntegral_mul_fourierChar_dualSubmodule
    MeasureTheory.volume (innerₗ (EuclideanSpace ℝ (Fin n))) (inner_nondegenerate n) M f u
  rw [inner_flip_eq n] at h_poisson h_sum
  have h_term : ∀ y : dual M,
      VectorFourier.fourierIntegral 𝐞 MeasureTheory.volume
        (innerₗ (EuclideanSpace ℝ (Fin n))) (⇑f) (y : EuclideanSpace ℝ (Fin n)) *
        (𝐞 (innerₗ (EuclideanSpace ℝ (Fin n)) u (y : EuclideanSpace ℝ (Fin n))) : ℂ) =
      ((w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n)) : ℝ) : ℂ) *
          (𝐞 (inner ℝ u (y : EuclideanSpace ℝ (Fin n))) : ℂ) := by
    intro y
    rw [fourier_schwartz_rho hw f hf]
    push_cast
    rfl
  have h_lhs : (∑' x : M, f (u + (x : EuclideanSpace ℝ (Fin n)))) =
      ((∑' k : M, rho w ((k : EuclideanSpace ℝ (Fin n)) + u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    rw [hf, add_comm u]
  refine ⟨?_, ?_⟩
  · rw [← h_lhs, h_poisson]
    congr 1
    exact tsum_congr h_term
  · have h_norm := h_sum.norm
    refine h_norm.congr fun y => ?_
    rw [h_term y, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.le n) (rho_nonneg _ _))]
variable {n : ℕ}
lemma mass_eq (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) :
    (∑' k : M, rho w (k : EuclideanSpace ℝ (Fin n))) =
      (ZLattice.covolume M)⁻¹ * ∑' y : dual M, w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨h, -⟩ := poisson M hw 0
  apply Complex.ofReal_injective
  have h' : (∑' k : M, rho w ((k : EuclideanSpace ℝ (Fin n)) + 0)) =
      ∑' k : M, rho w (k : EuclideanSpace ℝ (Fin n)) := by simp
  rw [← h', h]
  push_cast
  congr 1
  refine tsum_congr fun y => ?_
  simp
lemma shift_le (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) (u : EuclideanSpace ℝ (Fin n)) :
    (∑' k : M, rho w ((k : EuclideanSpace ℝ (Fin n)) + u)) ≤
      ∑' k : M, rho w (k : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨h, hs⟩ := poisson M hw u
  rw [mass_eq M hw]
  have h_cov_pos : 0 < ZLattice.covolume M := ZLattice.covolume_pos M MeasureTheory.volume
  have hn := congrArg norm h
  rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => rho_nonneg _ _), norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg h_cov_pos.le] at hn
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h_cov_pos.le)
  have hs' : Summable (fun y : dual M => ‖((w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n)) : ℝ) : ℂ) *
          (𝐞 (inner ℝ u (y : EuclideanSpace ℝ (Fin n))) : ℂ)‖) := by
    refine hs.congr fun y => ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.le n) (rho_nonneg _ _))]
  refine (norm_tsum_le_tsum_norm hs').trans (le_of_eq (tsum_congr fun y => ?_))
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.le n) (rho_nonneg _ _))]
lemma shift_ge (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) (u : EuclideanSpace ℝ (Fin n)) :
    2 * ((ZLattice.covolume M)⁻¹ * w ^ n) - ∑' k : M, rho w (k : EuclideanSpace ℝ (Fin n)) ≤
      ∑' k : M, rho w ((k : EuclideanSpace ℝ (Fin n)) + u) := by
  obtain ⟨h, hs⟩ := poisson M hw u
  rw [mass_eq M hw]
  have h_cov_pos : 0 < ZLattice.covolume M := ZLattice.covolume_pos M MeasureTheory.volume
  set a : dual M → ℝ := fun y => w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n)) with ha
  set term : dual M → ℂ := fun y => ((a y : ℝ) : ℂ) *
    (𝐞 (inner ℝ u (y : EuclideanSpace ℝ (Fin n))) : ℂ) with hterm
  have ha_nn : ∀ y, 0 ≤ a y := fun y => mul_nonneg (pow_nonneg hw.le n) (rho_nonneg _ _)
  have hnorm : ∀ y, ‖term y‖ = a y := by
    intro y
    rw [hterm, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (ha_nn y)]
  have hts : Summable term := by
    refine Summable.of_norm ?_
    exact hs.congr fun y => (hnorm y).symm
  have h_compl : ({0} : Set (dual M))ᶜ = {y : dual M | y ≠ 0} := by
    ext y; simp
  have h_split := (hts.tsum_subtype_add_tsum_subtype_compl ({0} : Set (dual M))).symm
  rw [tsum_singleton 0 term, h_compl] at h_split
  have h_split_a := (hs.tsum_subtype_add_tsum_subtype_compl ({0} : Set (dual M))).symm
  rw [tsum_singleton 0 a, h_compl] at h_split_a
  change ∑' y : dual M, term y = term 0 + ∑' y : {y : dual M // y ≠ 0}, term y.1 at h_split
  change ∑' y : dual M, a y = a 0 + ∑' y : {y : dual M // y ≠ 0}, a y.1 at h_split_a
  have ha0 : a 0 = w ^ n := by simp [ha, rho]
  have ht0 : term 0 = ((w ^ n : ℝ) : ℂ) := by
    rw [hterm]; simp [ha0]
  set R := ∑' y : {y : dual M // y ≠ 0}, term y.1
  set Ra := ∑' y : {y : dual M // y ≠ 0}, a y.1
  have hR : ‖R‖ ≤ Ra := by
    have hsub : Summable (fun y : {y : dual M // y ≠ 0} => ‖term y.1‖) :=
      (hts.subtype {y : dual M | y ≠ 0}).norm
    refine (norm_tsum_le_tsum_norm hsub).trans (le_of_eq (tsum_congr fun y => hnorm y.1))
  set S := ∑' k : M, rho w ((k : EuclideanSpace ℝ (Fin n)) + u)
  have hre : S = (ZLattice.covolume M)⁻¹ * (w ^ n + R.re) := by
    have := congrArg Complex.re h
    rw [h_split, ht0] at this
    simp only [Complex.ofReal_re] at this
    rw [this, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have hRre : -Ra ≤ R.re := by
    have := Complex.abs_re_le_norm R
    have := neg_abs_le R.re
    linarith
  rw [hre, h_split_a, ha0]
  have hc := inv_nonneg.mpr h_cov_pos.le
  nlinarith
lemma mass_scale (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w t : ℝ} (hw : 0 < w) (ht : 1 ≤ t) :
    (∑' k : M, rho (w * t) (k : EuclideanSpace ℝ (Fin n))) ≤
      t ^ n * ∑' k : M, rho w (k : EuclideanSpace ℝ (Fin n)) := by
  have hwt : 0 < w * t := mul_pos hw (by linarith)
  rw [mass_eq M hw, mass_eq M hwt]
  have h_cov_pos : 0 < ZLattice.covolume M := ZLattice.covolume_pos M MeasureTheory.volume
  have hs1 := (poisson M hw 0).2
  have hs2 := (poisson M hwt 0).2
  calc (ZLattice.covolume M)⁻¹ * ∑' y : dual M, (w * t) ^ n * rho (1 / (w * t)) (y : EuclideanSpace ℝ (Fin n))
      ≤ (ZLattice.covolume M)⁻¹ * ∑' y : dual M, t ^ n * (w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n))) :=
        mul_le_mul_of_nonneg_left (hs2.tsum_le_tsum (fun y => ?_) (hs1.mul_left (t ^ n)))
          (inv_nonneg.mpr h_cov_pos.le)
    _ = t ^ n * ((ZLattice.covolume M)⁻¹ * ∑' y : dual M, w ^ n * rho (1 / w) (y : EuclideanSpace ℝ (Fin n))) := by
        rw [tsum_mul_left]; ring
  rw [mul_pow, mul_comm (w ^ n) (t ^ n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw.le n))
    (pow_nonneg (by linarith) n)
  unfold rho
  apply Real.exp_le_exp.mpr
  have h1 : -Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (1 / (w * t)) ^ 2 =
      -(Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 * w ^ 2) * t ^ 2 := by
    field_simp
  have h2 : -Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (1 / w) ^ 2 =
      -(Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 * w ^ 2) := by
    field_simp
  rw [h1, h2]
  have hp : 0 ≤ Real.pi * ‖(y : EuclideanSpace ℝ (Fin n))‖ ^ 2 * w ^ 2 := by positivity
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  nlinarith
lemma mass_pos (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) :
    (ZLattice.covolume M)⁻¹ * w ^ n ≤ ∑' k : M, rho w (k : EuclideanSpace ℝ (Fin n)) := by
  have h := shift_ge M hw 0
  simp only [add_zero] at h
  linarith
lemma mass_summable (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) :
    Summable (fun k : M => rho w (k : EuclideanSpace ℝ (Fin n))) := by
  have h := mass_pos M hw
  have h_cov_pos : 0 < ZLattice.covolume M := ZLattice.covolume_pos M MeasureTheory.volume
  have hp : 0 < (ZLattice.covolume M)⁻¹ * w ^ n := by positivity
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at h
  linarith
lemma shift_summable (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology M] [IsZLattice ℝ M] {w : ℝ} (hw : 0 < w) (u : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : M => rho w ((k : EuclideanSpace ℝ (Fin n)) + u)) := by
  have h2w : 0 < 2 * w := by positivity
  refine Summable.of_nonneg_of_le (fun k => rho_nonneg _ _) (fun k => ?_)
    ((mass_summable M h2w).mul_left (Real.exp (Real.pi * ‖u‖ ^ 2 / w ^ 2)))
  unfold rho
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set A := ‖(k : EuclideanSpace ℝ (Fin n)) + u‖
  set U := ‖u‖
  set K := ‖(k : EuclideanSpace ℝ (Fin n))‖
  have htri : K ≤ A + U := by
    have := norm_add_le ((k : EuclideanSpace ℝ (Fin n)) + u) (-u)
    simpa [K, A, U] using this
  have hA : 0 ≤ A := norm_nonneg _
  have hU : 0 ≤ U := norm_nonneg _
  have hK : 0 ≤ K := norm_nonneg _
  have key : K ^ 2 / 4 ≤ A ^ 2 + U ^ 2 := by
    nlinarith [mul_le_mul htri htri hK (by positivity), sq_nonneg (A - U)]
  calc -Real.pi * A ^ 2 / w ^ 2 = (Real.pi / w ^ 2) * (-A ^ 2) := by ring
    _ ≤ (Real.pi / w ^ 2) * (U ^ 2 - K ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = Real.pi * U ^ 2 / w ^ 2 + -Real.pi * K ^ 2 / (2 * w) ^ 2 := by field_simp; ring
lemma rho_tail {w t R : ℝ} (hw : 0 < w) (ht : 1 ≤ t) (x : EuclideanSpace ℝ (Fin n))
    (hR : 0 ≤ R) (hx : R ≤ ‖x‖) :
    rho w x ≤ Real.exp (-Real.pi * R ^ 2 / w ^ 2 * (1 - 1 / t ^ 2)) * rho (w * t) x := by
  unfold rho
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hq : 0 ≤ 1 - 1 / t ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact ht2
  have hxR : R ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
  calc -Real.pi * ‖x‖ ^ 2 / w ^ 2
      = -Real.pi * ‖x‖ ^ 2 / w ^ 2 * (1 - 1 / t ^ 2) + -Real.pi * ‖x‖ ^ 2 / (w * t) ^ 2 := by
        field_simp; ring
    _ ≤ -Real.pi * R ^ 2 / w ^ 2 * (1 - 1 / t ^ 2) + -Real.pi * ‖x‖ ^ 2 / (w * t) ^ 2 := by
        gcongr ?_ + _
        refine mul_le_mul_of_nonneg_right ?_ hq
        have hpi := Real.pi_pos
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
lemma numeric {n : ℕ} (hn : 2 ≤ n) :
    2 * (2 * Real.exp (-(12 * Real.pi / 25))) ^ n +
      (3 / 2 * Real.exp (-(125 * Real.pi / 576))) ^ n < 1 := by
  have hpi := Real.pi_gt_d4
  have he := Real.exp_one_gt_d9
  set q1 := 2 * Real.exp (-(12 * Real.pi / 25))
  set q2 := 3 / 2 * Real.exp (-(125 * Real.pi / 576))
  have hq1 : 0 ≤ q1 := by positivity
  have hq2 : 0 ≤ q2 := by positivity
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he' : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [this]; norm_num at he'; linarith
  have hq1sq : q1 ^ 2 ≤ 1 / 5 := by
    have : q1 ^ 2 = 4 * Real.exp (-(24 * Real.pi / 25)) := by
      simp only [q1, mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    rw [this]
    have h1 : Real.exp (-(24 * Real.pi / 25)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    have h4 : (Real.exp 3)⁻¹ ≤ 1 / 20 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
    linarith
  have hq2sq : q2 ^ 2 ≤ 59 / 100 := by
    have : q2 ^ 2 = 9 / 4 * Real.exp (-(250 * Real.pi / 576)) := by
      simp only [q2, mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    rw [this]
    have h1 : Real.exp (-(250 * Real.pi / 576)) ≤ Real.exp (-(1 + 3634 / 10000)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (38850 / 10000 : ℝ) ≤ Real.exp (1 + 3634 / 10000) := by
      rw [Real.exp_add]
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3634 / 10000 by norm_num)
      have := mul_le_mul he.le this (by norm_num) (by positivity)
      norm_num at this ⊢
      linarith
    have h3' : Real.exp (-(1 + 3634 / 10000)) ≤ 10000 / 38850 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hq1le : q1 ≤ 1 := by nlinarith
  have hq2le : q2 ≤ 1 := by nlinarith
  have a1 : q1 ^ n ≤ q1 ^ 2 := pow_le_pow_of_le_one hq1 hq1le hn
  have a2 : q2 ^ n ≤ q2 ^ 2 := pow_le_pow_of_le_one hq2 hq2le hn
  linarith
end L23P
open MeasureTheory Filter Topology FourierTransform RegevLWE.GaussConv RegevLWE.SmoothingLB
open scoped FourierTransform SchwartzMap
namespace L23P
lemma dual_eq_span {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin n))),
      dual L = Submodule.span ℤ (Set.range b) := by
  classical
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b₀ := Module.Free.chooseBasis ℤ ↥L
  let b := b₀.ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range b) = L := b₀.ofZLatticeBasis_span ℝ
  refine ⟨Module.Free.ChooseBasisIndex ℤ ↥L, inferInstance,
    LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin n))) (inner_nondegenerate n) b, ?_⟩
  change LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L = _
  conv_lhs => rw [← hspan]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis
    (innerₗ (EuclideanSpace ℝ (Fin n))) (inner_nondegenerate n) b
instance instDiscreteTopologyDual {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dual L) := by
  obtain ⟨ι, _, b, h⟩ := dual_eq_span L
  rw [h]
  infer_instance
instance instIsZLatticeDual {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (dual L) := by
  obtain ⟨ι, _, b, h⟩ := dual_eq_span L
  exact ⟨by rw [h]; exact ZSpan.span_top b⟩
lemma dualBasis_dualBasis_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin n))) :
    LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin n))) (inner_nondegenerate n)
      (LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (Fin n))) (inner_nondegenerate n) b) = b := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := innerₗ (EuclideanSpace ℝ (Fin n))
  let hB := inner_nondegenerate n
  let b' := LinearMap.BilinForm.dualBasis B hB b
  let b'' := LinearMap.BilinForm.dualBasis B hB b'
  ext i : 1
  change b'' i = b i
  rw [← sub_eq_zero]
  apply hB.1 (b'' i - b i)
  intro w
  have hw : ∀ j, (B (b'' i - b i)) (b' j) = 0 := by
    intro j
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    have h1 : B (b'' i) (b' j) = if j = i then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left hB b' i j
    have h2 : B (b i) (b' j) = if j = i then 1 else 0 := by
      change inner ℝ (b i) (b' j) = _
      rw [real_inner_comm]
      change B (b' j) (b i) = _
      rw [LinearMap.BilinForm.apply_dualBasis_left hB b j i]
      by_cases h : i = j <;> simp [h, eq_comm]
    rw [h1, h2]
  rw [← b'.sum_repr w, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, hw j, smul_zero]
lemma dual_dual_eq {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    dual (dual L) = L := by
  classical
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b₀ := Module.Free.chooseBasis ℤ ↥L
  let b := b₀.ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range b) = L := b₀.ofZLatticeBasis_span ℝ
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := innerₗ (EuclideanSpace ℝ (Fin n))
  let hB := inner_nondegenerate n
  have h1 : dual L = Submodule.span ℤ (Set.range (LinearMap.BilinForm.dualBasis B hB b)) := by
    change LinearMap.BilinForm.dualSubmodule B L = _
    conv_lhs => rw [← hspan]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis B hB b
  have h2 : dual (dual L) =
      Submodule.span ℤ (Set.range (LinearMap.BilinForm.dualBasis B hB (LinearMap.BilinForm.dualBasis B hB b))) := by
    change LinearMap.BilinForm.dualSubmodule B (dual L) = _
    rw [h1]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis B hB (LinearMap.BilinForm.dualBasis B hB b)
  rw [h2, dualBasis_dualBasis_eq b, hspan]
lemma nonempty_nonzero_lattice {n : ℕ} (hn : 0 < n)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M] [IsZLattice ℝ M] :
    Nonempty {y : M // y ≠ 0} := by
  have hrank : 0 < Module.finrank ℤ M := by
    rw [ZLattice.rank ℝ M, finrank_euclideanSpace_fin]
    exact hn
  have : Nontrivial M := Module.finrank_pos_iff.mp hrank
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  exact ⟨⟨y, hy⟩⟩
lemma exists_norm_eq_lambda1 {n : ℕ} (hn : 0 < n)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology M] [IsZLattice ℝ M] :
    ∃ v ∈ M, v ≠ 0 ∧ ‖v‖ = lambda1 M := by
  obtain ⟨⟨y₀, hy₀⟩⟩ := nonempty_nonzero_lattice hn M
  let v₀ : EuclideanSpace ℝ (Fin n) := y₀
  have hv₀_mem : v₀ ∈ M := y₀.2
  have hv₀_ne : v₀ ≠ 0 := Submodule.coe_eq_zero.not.mpr hy₀
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {v | v ∈ M ∧ v ≠ 0 ∧ ‖v‖ ≤ ‖v₀‖}
  have hS₀_ne : S₀.Nonempty := ⟨v₀, hv₀_mem, hv₀_ne, le_rfl⟩
  have hS₀_fin : S₀.Finite := by
    have : DiscreteTopology M.toAddSubgroup := (inferInstance : DiscreteTopology M)
    have hball : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖v₀‖ ∩
        (M.toAddSubgroup : Set (EuclideanSpace ℝ (Fin n)))).Finite :=
      Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_closedBall inferInstance
    refine hball.subset (fun v hv => ?_)
    exact ⟨Metric.mem_closedBall.mpr (by simpa using hv.2.2), hv.1⟩
  let R₀ : Set ℝ := (fun v => ‖v‖) '' S₀
  have hR₀_ne : R₀.Nonempty := hS₀_ne.image _
  have hR₀_fin : R₀.Finite := hS₀_fin.image _
  obtain ⟨r₀, hr₀_least⟩ := hR₀_fin.isCompact.exists_isLeast hR₀_ne
  obtain ⟨v, hv_S₀, hv_norm⟩ := hr₀_least.1
  dsimp at hv_norm
  refine ⟨v, hv_S₀.1, hv_S₀.2.1, ?_⟩
  rw [hv_norm]
  unfold lambda1
  have h_least : IsLeast {r : ℝ | ∃ w ∈ M, w ≠ 0 ∧ ‖w‖ = r} r₀ := by
    refine ⟨⟨v, hv_S₀.1, hv_S₀.2.1, hv_norm⟩, ?_⟩
    rintro r ⟨w, hw_mem, hw_ne, rfl⟩
    by_cases hw : ‖w‖ ≤ ‖v₀‖
    · exact hr₀_least.2 ⟨w, ⟨hw_mem, hw_ne, hw⟩, rfl⟩
    · have hr₀_le_v₀ : r₀ ≤ ‖v₀‖ := hr₀_least.2 ⟨v₀, ⟨hv₀_mem, hv₀_ne, le_rfl⟩, rfl⟩
      linarith
  exact h_least.csInf_eq.symm
lemma norm_ge_lambda1 {n : ℕ} (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv_mem : v ∈ M) (hv_ne : v ≠ 0) :
    lambda1 M ≤ ‖v‖ := by
  unfold lambda1
  exact csInf_le ⟨0, fun r ⟨w, _, _, hr⟩ => hr ▸ norm_nonneg w⟩ ⟨v, hv_mem, hv_ne, rfl⟩
lemma cover {n : ℕ} (K : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology K] [IsZLattice ℝ K] (hn : 2 ≤ n) {l : ℝ} (hl : 0 < l)
    (hdual : ∀ y ∈ dual K, y ≠ 0 → l ≤ ‖y‖) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ k ∈ K, ‖k + u‖ < n / (2 * l) := by
  by_contra hcon
  push Not at hcon
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  set s : ℝ := 5 * l / (4 * Real.sqrt n) with hs_def
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 25 * l ^ 2 / (16 * n) := by
    rw [hs_def, div_pow, mul_pow, mul_pow, hsq]; ring
  set w : ℝ := 1 / s with hw_def
  have hw : 0 < w := by positivity
  set r : ℝ := n / (2 * l) with hr_def
  have hr : 0 ≤ r := by positivity
  have h1w : 1 / w = s := by rw [hw_def, one_div_one_div]
  have h_cov_pos : 0 < ZLattice.covolume K := ZLattice.covolume_pos K MeasureTheory.volume
  have hE1 : Real.exp (-Real.pi * r ^ 2 / w ^ 2 * (1 - 1 / (3 / 2) ^ 2)) =
      Real.exp (-(125 * Real.pi / 576)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    have : r ^ 2 / w ^ 2 = 25 * n / 64 := by
      rw [hw_def, one_div, inv_pow, div_inv_eq_mul, hs2, hr_def]
      field_simp
      ring
    rw [mul_div_assoc, this]
    ring
  have hE2 : Real.exp (-Real.pi * l ^ 2 / s ^ 2 * (1 - 1 / 2 ^ 2)) =
      Real.exp (-(12 * Real.pi / 25)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    have : l ^ 2 / s ^ 2 = 16 * n / 25 := by
      rw [hs2]
      field_simp
    rw [mul_div_assoc, this]
    ring
  set E1 := Real.exp (-Real.pi * r ^ 2 / w ^ 2 * (1 - 1 / (3 / 2) ^ 2)) with hE1_def
  set E2 := Real.exp (-Real.pi * l ^ 2 / s ^ 2 * (1 - 1 / 2 ^ 2)) with hE2_def
  have hE1nn : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2nn : 0 ≤ E2 := (Real.exp_pos _).le
  set b := ∑' k : K, rho w (k : EuclideanSpace ℝ (Fin n)) with hb_def
  set A := ∑' y : dual K, rho s (y : EuclideanSpace ℝ (Fin n)) with hA_def
  have hw32 : 0 < w * (3 / 2) := by positivity
  have hB := shift_ge K hw u
  have hT : ∑' k : K, rho w ((k : EuclideanSpace ℝ (Fin n)) + u) ≤
      E1 * ∑' k : K, rho (w * (3 / 2)) ((k : EuclideanSpace ℝ (Fin n)) + u) := by
    rw [← tsum_mul_left]
    exact (shift_summable K hw u).tsum_le_tsum
      (fun k => rho_tail hw (by norm_num) _ hr (hcon k k.2))
      ((shift_summable K hw32 u).mul_left _)
  have hA' := shift_le K hw32 u
  have hC := mass_scale K hw (t := 3 / 2) (by norm_num)
  have hb := mass_eq K hw
  rw [h1w, tsum_mul_left] at hb
  have hsum1 : Summable (fun y : dual K => if y = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : dual K) (1 : ℝ)).summable
  have hs2' : 0 < s * 2 := by positivity
  have hL : A ≤ 1 + E2 * ∑' y : dual K, rho (s * 2) (y : EuclideanSpace ℝ (Fin n)) := by
    calc A ≤ ∑' y : dual K, ((if y = 0 then (1 : ℝ) else 0) +
          E2 * rho (s * 2) (y : EuclideanSpace ℝ (Fin n))) := by
          refine (mass_summable (dual K) hs).tsum_le_tsum (fun y => ?_)
            (hsum1.add ((mass_summable (dual K) hs2').mul_left E2))
          by_cases hy : y = 0
          · subst hy
            have : 0 ≤ E2 * rho (s * 2) ((0 : dual K) : EuclideanSpace ℝ (Fin n)) :=
              mul_nonneg hE2nn (rho_nonneg _ _)
            simp only [if_true]
            simp [rho] at this ⊢
            linarith
          · have hy' : (y : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
              simpa using hy
            have := rho_tail hs (t := 2) (by norm_num) (y : EuclideanSpace ℝ (Fin n)) hl.le
              (hdual y y.2 hy')
            simp only [hy, if_false, zero_add]
            exact this
      _ = 1 + E2 * ∑' y : dual K, rho (s * 2) (y : EuclideanSpace ℝ (Fin n)) := by
          rw [hsum1.tsum_add ((mass_summable (dual K) hs2').mul_left E2), tsum_ite_eq,
            tsum_mul_left]
  have hC2 := mass_scale (dual K) hs (t := 2) (by norm_num)
  have hnum := numeric hn
  rw [mul_pow, mul_pow, ← hE1, ← hE2] at hnum
  set x := E2 * 2 ^ n
  set z := E1 * (3 / 2) ^ n
  have hxx : 2 ^ n * E2 = x := by ring
  have hzz : (3 / 2) ^ n * E1 = z := by ring
  rw [hxx, hzz] at hnum
  have hznn : 0 ≤ z := by positivity
  have hxnn : 0 ≤ x := by positivity
  have hAnn : 0 ≤ A := tsum_nonneg fun _ => rho_nonneg _ _
  set C := (ZLattice.covolume K)⁻¹ * w ^ n with hC_def
  have hCpos : 0 < C := by positivity
  have hbCA : b = C * A := by
    rw [hC_def, hA_def, hb_def, hb]; ring
  have hAx : A ≤ 1 + x * A := by
    have := mul_le_mul_of_nonneg_left hC2 hE2nn
    calc A ≤ 1 + E2 * ∑' y : dual K, rho (s * 2) (y : EuclideanSpace ℝ (Fin n)) := hL
      _ ≤ 1 + E2 * (2 ^ n * A) := by linarith
      _ = 1 + x * A := by ring
  have hzb : 2 * C - b ≤ z * b := by
    have := mul_le_mul_of_nonneg_left hA' hE1nn
    have h2 := mul_le_mul_of_nonneg_left hC hE1nn
    calc 2 * C - b ≤ E1 * ∑' k : K, rho (w * (3 / 2)) ((k : EuclideanSpace ℝ (Fin n)) + u) :=
          hB.trans hT
      _ ≤ E1 * ((3 / 2) ^ n * b) := by linarith
      _ = z * b := by ring
  rw [hbCA] at hzb
  have h2 : 2 ≤ (1 + z) * A := by
    by_contra hlt
    push Not at hlt
    have h5 : 0 < C * (2 - (1 + z) * A) := mul_pos hCpos (by linarith)
    have h6 : C * (2 - (1 + z) * A) = 2 * C - C * A - z * (C * A) := by ring
    linarith
  have hx1 : x < 1 := by linarith
  have h3 : 2 * (1 - x) ≤ (1 + z) * A * (1 - x) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have h7 : A * (1 - x) ≤ 1 := by
    have : A * (1 - x) = A - x * A := by ring
    linarith
  have h4 : (1 + z) * (A * (1 - x)) ≤ (1 + z) * 1 :=
    mul_le_mul_of_nonneg_left h7 (by linarith)
  have h8 : (1 + z) * A * (1 - x) = (1 + z) * (A * (1 - x)) := by ring
  linarith
end L23P
open MeasureTheory Filter Topology RegevLWE.GaussConv RegevLWE.SmoothingLB ChvatalOneHard398.SAT
namespace L23P
lemma exists_basis {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0) :
    ∃ b : Module.Basis (Fin m) ℝ (E m), lattice B = Submodule.span ℤ (Set.range b) := by
  have hli : LinearIndependent ℝ (fun j : Fin m => (WithLp.toLp 2 (fun i : Fin m => B i j) : E m)) := by
    have h0 : LinearIndependent ℝ (fun j : Fin m => (fun i : Fin m => B i j)) := by
      have := Matrix.linearIndependent_rows_of_det_ne_zero (A := B.transpose)
        (by rwa [Matrix.det_transpose])
      exact this
    exact h0.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
      (LinearEquiv.ker _)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl
lemma mem_dual_lattice_of {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (w : E m)
    (h : ∀ j : Fin m, ∃ z : ℤ, (z : ℝ) = inner ℝ w (WithLp.toLp 2 (fun i : Fin m => B i j) : E m)) :
    w ∈ dual (lattice B) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨z, hz⟩ := h j
      rw [Submodule.mem_one]
      exact ⟨z, by simpa using hz⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
      rw [LinearMap.map_smul_of_tower]
      exact Submodule.smul_of_tower_mem _ a hx
lemma l1_le {m : ℕ} (v : E m) : ∑ i, |v i| ≤ Real.sqrt m * ‖v‖ := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
  have h2 : ‖v‖ ^ 2 = ∑ i, |v i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  rw [← h2] at h1
  have hnn : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ i, |v i| = Real.sqrt ((∑ i, |v i|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (m * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt m * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg v)]
theorem main {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0) (y : E m) :
    ∃ w ∈ RegevLWE.GaussConv.dual (lattice B),
      ∑ i, |w i-y i| ≤ (m : ℝ)^(3/2 : ℝ)/(2*RegevLWE.SmoothingLB.lambda1 (lattice B)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨b, hb⟩ := exists_basis B hB
  have key : ∀ L : Submodule ℤ (E m), L = Submodule.span ℤ (Set.range b) →
      ∃ _ : DiscreteTopology L, IsZLattice ℝ L := by
    rintro L rfl
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨inst1, inst2⟩ := key _ hb
  obtain ⟨v₀, hv₀, hv₀ne, hv₀n⟩ := exists_norm_eq_lambda1 hm (lattice B)
  have hlpos : 0 < lambda1 (lattice B) := by rw [← hv₀n]; exact norm_pos_iff.mpr hv₀ne
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ (3 / 2 : ℝ) = m * Real.sqrt m := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hmpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · 
    have hm1' : m = 1 := by omega
    subst hm1'
    set b0 := B 0 0 with hb0
    have hb0ne : b0 ≠ 0 := by
      have : B.det = B 0 0 := Matrix.det_unique B
      rw [this] at hB; exact hB
    let w : E 1 := WithLp.toLp 2 (fun _ => (round (y 0 * b0) : ℝ) / b0)
    refine ⟨w, ?_, ?_⟩
    · apply mem_dual_lattice_of
      intro j
      refine ⟨round (y 0 * b0), ?_⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp [w, PiLp.inner_apply, ← hb0]
      field_simp
    · 
      have hcol : (WithLp.toLp 2 (fun i : Fin 1 => B i 0) : E 1) ∈ lattice B :=
        Submodule.subset_span ⟨0, rfl⟩
      have hcolne : (WithLp.toLp 2 (fun i : Fin 1 => B i 0) : E 1) ≠ 0 := by
        intro h
        have := congrArg (fun v : E 1 => v 0) h
        simp at this
        exact hb0ne this
      have hcoln : ‖(WithLp.toLp 2 (fun i : Fin 1 => B i 0) : E 1)‖ = |b0| := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, hb0]
      have hle := norm_ge_lambda1 (lattice B) hcol hcolne
      rw [hcoln] at hle
      simp only [Fin.sum_univ_one, w, PiLp.toLp_apply, Nat.cast_one, Real.sqrt_one, mul_one]
      have hr := abs_sub_round (y 0 * b0)
      have habs : |(round (y 0 * b0) : ℝ) / b0 - y 0| = |y 0 * b0 - round (y 0 * b0)| / |b0| := by
        rw [← abs_div, abs_sub_comm]
        congr 1
        field_simp
      rw [habs, div_le_div_iff₀ (abs_pos.mpr hb0ne) (by positivity)]
      nlinarith [abs_nonneg (y 0 * b0 - round (y 0 * b0))]
  · 
    obtain ⟨k, hk, hkn⟩ := cover (dual (lattice B)) hm2 hlpos
      (fun z hz hzne => norm_ge_lambda1 (lattice B) (by rwa [dual_dual_eq] at hz) hzne) (-y)
    refine ⟨k, hk, ?_⟩
    have h1 := l1_le (k - y)
    simp only [PiLp.sub_apply] at h1
    rw [← sub_eq_add_neg] at hkn
    have hsq : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    calc ∑ i, |k i - y i| ≤ Real.sqrt m * ‖k - y‖ := h1
      _ ≤ Real.sqrt m * (m / (2 * lambda1 (lattice B))) :=
          mul_le_mul_of_nonneg_left hkn.le hsq
      _ = m * Real.sqrt m / (2 * lambda1 (lattice B)) := by ring
end L23P
open ChvatalOneHard398.SAT
theorem solution {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.det ≠ 0)
    (y : E m) :
    ∃ w ∈ RegevLWE.GaussConv.dual (lattice B),
      ∑ i, |w i-y i| ≤ (m : ℝ)^(3/2 : ℝ)/(2*RegevLWE.SmoothingLB.lambda1 (lattice B)) :=
  L23P.main B hB y
