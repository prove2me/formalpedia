-- Prove2me | Definitions.hex_c0.hex_6e.Def_PropK4Split02
-- name    : PropK4Split02
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T21:54:27.075318+00:00
-- url     : https://prove2.me/theorems/c06e503d-7c0c-56ce-88a9-dc710b37ac5b
-- title:
--   PropK4 split chunk 02
-- statement:
--   Chunk 02 of the split PropK4 (HeilmanPropeller.case_k4_strict) modular definition closure, importing Def_PropK4Split01.
-- source:
--   Local v4.33.1 port; see handoffs/prop-case_k4_strict-split2/manifest.json.

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_d1.hex_56.Def_PropK4Split01

open MeasureTheory ProbabilityTheory OAI.GaussianPropeller
open OAI.GaussianPropeller.Reduction
open scoped RealInnerProductSpace ENNReal

-- ===== GaussianCoordinates =====
section GaussianCoordinatesSec

namespace OAI

universe uE uι

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace GaussianPropeller.Analytic
section FamilyLaw
variable {E : Type uE} {ι : Type uι} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

lemma covariance_inner_stdGaussian (u v : E) :
    cov[fun x => ⟪u,x⟫, fun x => ⟪v,x⟫; stdGaussian E] = ⟪u,v⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian, innerSL_apply_apply]

lemma hasGaussianLaw_innerFamily (v : ι → E) :
    HasGaussianLaw (fun x : E => fun i => ⟪v i,x⟫) (stdGaussian E) := by
  exact (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
    (ContinuousLinearMap.pi (fun i => InnerProductSpace.toDual ℝ E (v i)))

lemma indep_innerFamily (v : ι → E) (hv : Pairwise (fun i j => ⟪v i,v j⟫ = 0)) :
    iIndepFun (fun i x => ⟪v i,x⟫) (stdGaussian E) := by
  exact (hasGaussianLaw_innerFamily v).iIndepFun_of_covariance_eq_zero
    (fun i j hij => (covariance_inner_stdGaussian _ _).trans (hv hij))

lemma map_inner_stdGaussian (v : E) :
    (stdGaussian E).map (fun x => ⟪v,x⟫) = gaussianReal 0 (‖v‖^2).toNNReal := by
  change (stdGaussian E).map (InnerProductSpace.toDual ℝ E v) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, LinearIsometryEquiv.norm_map]

lemma map_orthonormal_stdGaussian (v : ι → E) (hv : Orthonormal ℝ v) :
    (stdGaussian E).map (fun x => fun i => ⟪v i,x⟫) =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have hi := indep_innerFamily v (fun _ _ hij => hv.2 hij)
  rw [hi.map_fun_eq_pi_map (fun _ => by fun_prop)]
  congr 1
  funext i
  rw [map_inner_stdGaussian, hv.1 i]
  norm_num

end FamilyLaw

end GaussianPropeller.Analytic

namespace GaussianPropeller.Analytic

open scoped ENNReal

section TripleLaw
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_orthonormal_triple_stdGaussian (v : Fin 3 → E) (hv : Orthonormal ℝ v) :
    (stdGaussian E).map (fun x => (⟪v 0,x⟫, ⟪v 1,x⟫, ⟪v 2,x⟫)) =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hi := indep_innerFamily v (fun _ _ hij => hv.2 hij)
  have hm (i : Fin 3) : (stdGaussian E).map (fun x => ⟪v i,x⟫) = gaussianReal 0 1 := by
    rw [map_inner_stdGaussian, hv.1 i]
    norm_num
  have hp := hi.indepFun_prodMk (fun _ => by fun_prop) 1 2 0 (by decide) (by decide)
  rw [hp.symm.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hm,
    (hi.indepFun (by decide : (1:Fin 3) ≠ 2)).map_prod_eq_prod_map_map
      (by fun_prop) (by fun_prop), hm, hm]

lemma lintegral_orthonormal_triple (v : Fin 3 → E) (hv : Orthonormal ℝ v)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (⟪v 0,x⟫,⟪v 1,x⟫,⟪v 2,x⟫) ∂stdGaussian E =
      ∫⁻ s : ℝ, (∫⁻ u : ℝ, (∫⁻ w : ℝ, f (s,u,w) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  rw [← lintegral_map hf (by fun_prop), map_orthonormal_triple_stdGaussian v hv,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro s
  exact lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable

end TripleLaw
end GaussianPropeller.Analytic

end OAI
end GaussianCoordinatesSec

-- ===== PairIntegral =====
section PairIntegralSec

namespace OAI

universe uX

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianPropeller.PairIntegral

lemma integrableOn_pos_sub_pow (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun x : ℝ => (max (b-x) 0)^n) (Ici 0) := by
  by_cases hb : 0 ≤ b
  · have hi : IntegrableOn (fun x : ℝ => (max (b-x) 0)^n) (Icc 0 b) :=
      (by fun_prop : Continuous (fun x : ℝ => (max (b-x) 0)^n)).integrableOn_Icc
    have hz : IntegrableOn (fun x : ℝ => (max (b-x) 0)^n) (Ioi b) := by
      apply integrableOn_zero.congr_fun _ measurableSet_Ioi
      intro x hx
      have hx' : b ≤ x := le_of_lt hx
      simp only [max_eq_right (sub_nonpos.mpr hx'), zero_pow hn]
    simpa [Icc_union_Ioi_eq_Ici hb] using hi.union hz
  · apply integrableOn_zero.congr_fun _ measurableSet_Ici
    intro x hx
    have hx' : 0 ≤ x := hx
    simp only [max_eq_right (by linarith : b-x ≤ 0), zero_pow hn]

lemma integral_pos_sub_pow (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x : ℝ in Ici 0, (max (b-x) 0)^n = (max b 0)^(n+1)/(n+1) := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Ici (show Icc 0 b ⊆ Ici 0 from fun _ hx => hx.1)]
    · rw [setIntegral_congr_fun measurableSet_Icc (fun x hx =>
        congrArg (fun z : ℝ => z^n) (max_eq_left (by linarith [hx.2] : 0 ≤ b-x)))]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) b]
      simp [integral_pow]
    · intro x hx
      have hxb : b < x := lt_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)
      simp [max_eq_right (by linarith : b-x ≤ 0), hn]
  · rw [max_eq_right (le_of_not_ge hb)]
    simp only [zero_pow (Nat.succ_ne_zero n), zero_div]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx' : 0 ≤ x := hx
    simp only [max_eq_right (by linarith : b-x ≤ 0), zero_pow hn]

lemma lintegral_pos_sub_pow (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x : ℝ in Ici 0, ENNReal.ofReal ((max (b-x) 0)^n) =
      ENNReal.ofReal ((max b 0)^(n+1)/(n+1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_pos_sub_pow b hn)
    (ae_of_all _ (fun _ => pow_nonneg (le_max_right _ _) _)), integral_pos_sub_pow b hn]

lemma lintegral_triangle_shifted (s : ℝ) :
    ∫⁻ a : ℝ in Ici 0, ∫⁻ b : ℝ in Ici 0,
      ENNReal.ofReal (max (3*s-a-b) 0) = ENNReal.ofReal ((max (3*s) 0)^3/6) := by
  have hl (c : ℝ) : ∫⁻ b : ℝ in Ici 0, ENNReal.ofReal (max (c-b) 0) =
      ENNReal.ofReal ((max c 0)^2/2) := by
    simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using
      lintegral_pos_sub_pow c (by decide : (1:ℕ) ≠ 0)
  simp_rw [hl]
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_pos_sub_pow _ (by decide : (2:ℕ) ≠ 0)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

lemma gaussianPDF_std_le (x : ℝ) :
    gaussianPDF 0 1 x ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) := by
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have he : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)

lemma lintegral_gaussian_std_le (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * ∫⁻ x, f x := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * f x :=
      lintegral_mono (fun x => by
        simpa only [mul_comm, Pi.mul_apply] using
          mul_le_mul_right (gaussianPDF_std_le x) (f x))
    _ = _ := lintegral_const_mul _ hf

lemma lintegral_affine_volume (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b : ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ x : ℝ, f (a*x+b) = ENNReal.ofReal |a⁻¹| * ∫⁻ u, f u := by
  have hm := lintegral_map (μ := (volume : Measure ℝ))
    (f := fun u => f (u+b)) (g := fun x => a*x)
    (by fun_prop) (by fun_prop)
  rw [← hm, Real.map_volume_mul_left ha, lintegral_smul_measure,
    lintegral_add_right_eq_self]
  rfl

lemma lintegral_affine_gaussian_le (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, f (a*x+b) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi)*a)⁻¹) * ∫⁻ u, f u := by
  calc
    _ ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * ∫⁻ x : ℝ, f (a*x+b) :=
      lintegral_gaussian_std_le _ (by fun_prop)
    _ = _ := by
      rw [lintegral_affine_volume f hf b ha.ne', ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      simp only [abs_of_pos (inv_pos.mpr ha), mul_inv_rev, mul_comm]

noncomputable def triangle (s u v : ℝ) : ℝ≥0∞ :=
  if u ≤ s then if v ≤ s then ENNReal.ofReal (max (s+u+v) 0) else 0 else 0

lemma measurable_triangle : Measurable (fun p : ℝ × ℝ × ℝ => triangle p.1 p.2.1 p.2.2) := by
  unfold triangle
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const) measurable_const

lemma lintegral_triangle (s : ℝ) :
    ∫⁻ u : ℝ, ∫⁻ v : ℝ, triangle s u v = ENNReal.ofReal ((max (3*s) 0)^3/6) := by
  calc
    _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, triangle s (s-a) (s-b) := by
      simp only [lintegral_sub_left_eq_self]
      exact (lintegral_sub_left_eq_self (fun u : ℝ => ∫⁻ v : ℝ, triangle s u v) s).symm
    _ = ∫⁻ a : ℝ in Ici 0, ∫⁻ b : ℝ in Ici 0,
        ENNReal.ofReal (max (3*s-a-b) 0) := by
      have hfun (a b : ℝ) : triangle s (s-a) (s-b) =
          (Ici (0:ℝ)).indicator (fun a => (Ici (0:ℝ)).indicator
            (fun b => ENNReal.ofReal (max (3*s-a-b) 0)) b) a := by
        simp only [triangle, Set.indicator, mem_Ici]
        simp only [show s-a ≤ s ↔ 0 ≤ a by constructor <;> intro h <;> linarith,
          show s-b ≤ s ↔ 0 ≤ b by constructor <;> intro h <;> linarith,
          show s+(s-a)+(s-b) = 3*s-a-b by ring]
      simp_rw [hfun]
      have hint (a : ℝ) :
          (∫⁻ b : ℝ, (Ici (0:ℝ)).indicator (fun a => (Ici (0:ℝ)).indicator
            (fun b => ENNReal.ofReal (max (3*s-a-b) 0)) b) a) =
          (Ici (0:ℝ)).indicator (fun a => ∫⁻ b : ℝ in Ici 0,
            ENNReal.ofReal (max (3*s-a-b) 0)) a := by
        by_cases ha : 0 ≤ a
        · simp only [Set.indicator, mem_Ici, if_pos ha]
          simpa only [Set.indicator, mem_Ici] using lintegral_indicator measurableSet_Ici
            (fun b : ℝ => ENNReal.ofReal (max (3*s-a-b) 0))
        · simp only [Set.indicator, mem_Ici, if_neg ha, lintegral_zero]
      simp_rw [hint]
      exact lintegral_indicator measurableSet_Ici _
    _ = _ := lintegral_triangle_shifted s

lemma lintegral_gaussian_pair_le (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ x : ℝ, (∫⁻ y : ℝ, f (a*x,b*x+c*y) ∂gaussianReal 0 1) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((2*Real.pi*a*c)⁻¹) * ∫⁻ u : ℝ, ∫⁻ v : ℝ, f (u,v) := by
  let k := ENNReal.ofReal ((Real.sqrt (2*Real.pi)*c)⁻¹)
  have hm : Measurable (fun u : ℝ => ∫⁻ v : ℝ, f (u,v)) := hf.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ x : ℝ, k * (∫⁻ v : ℝ, f (a*x,v)) ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro x
      simpa only [add_comm, k] using lintegral_affine_gaussian_le
        (fun v => f (a*x,v)) (by fun_prop) (b*x) hc
    _ = k * (∫⁻ x : ℝ, (∫⁻ v : ℝ, f (a*x,v)) ∂gaussianReal 0 1) :=
      lintegral_const_mul k (hm.comp (by fun_prop))
    _ ≤ k * (ENNReal.ofReal ((Real.sqrt (2*Real.pi)*a)⁻¹) *
        ∫⁻ u : ℝ, ∫⁻ v : ℝ, f (u,v)) := by
      gcongr
      simpa only [add_zero] using lintegral_affine_gaussian_le _ hm 0 ha
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← mul_inv]
      congr 1
      calc
        _ = (Real.sqrt (2*Real.pi))^2*a*c := by ring
        _ = _ := by rw [Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]

lemma integral_pos_cube_gaussian :
    ∫ x : ℝ, (max x 0)^3 ∂gaussianReal 0 1 = 2/Real.sqrt (2*Real.pi) := by
  have hc : ∫ x : ℝ in Ioi 0, x^3*Real.exp (-(1/2:ℝ)*x^2) = 2 := by
    have hh := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.rpow_natCast, Real.rpow_neg, Real.Gamma_nat_eq_factorial] at hh
    simpa only [neg_mul] using hh
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • (max x 0)^3) =
      (Real.sqrt (2*Real.pi))⁻¹ • (fun x : ℝ => (max x 0)^3*Real.exp (-(1/2:ℝ)*x^2)) := by
    ext x
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, Pi.smul_apply,
      smul_eq_mul]
    rw [show -(x^2)/2 = -(1/2:ℝ)*x^2 by ring]
    ring
  rw [hf]
  change (∫ x : ℝ, (Real.sqrt (2*Real.pi))⁻¹ * ((max x 0)^3*Real.exp (-(1/2:ℝ)*x^2))) = _
  rw [integral_const_mul]
  have hs : ∫ x : ℝ, (max x 0)^3*Real.exp (-(1/2:ℝ)*x^2) = 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))]
    · rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
        rw [max_eq_left (le_of_lt hx)])]
      exact hc
    · intro x hx
      have hx' : x ≤ 0 := le_of_not_gt hx
      simp [max_eq_right hx']
  rw [hs]
  ring

end GaussianPropeller.PairIntegral

namespace GaussianPropeller.PairIntegral

lemma integrable_pos_cube_gaussian :
    Integrable (fun x : ℝ => (max x 0)^3) (gaussianReal 0 1) := by
  have hi : Integrable (fun x : ℝ => ‖x‖^3) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 3).integrable_norm_pow (by decide : (3:ℕ) ≠ 0)
  apply hi.mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma lintegral_pos_cube_gaussian :
    ∫⁻ x : ℝ, ENNReal.ofReal ((max x 0)^3) ∂gaussianReal 0 1 =
      ENNReal.ofReal (2/Real.sqrt (2*Real.pi)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_pos_cube_gaussian
    (ae_of_all _ (fun _ => pow_nonneg (le_max_right _ _) _)), integral_pos_cube_gaussian]

lemma lintegral_triangle_gaussian {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ s : ℝ, (∫⁻ x : ℝ, (∫⁻ y : ℝ, triangle s (a*x) (b*x+c*y)
      ∂gaussianReal 0 1) ∂gaussianReal 0 1) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (9/(2*Real.pi*Real.sqrt (2*Real.pi)*a*c)) := by
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal ((max (3*s) 0)^3/6)) := by fun_prop
  calc
    _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((2*Real.pi*a*c)⁻¹) *
        ENNReal.ofReal ((max (3*s) 0)^3/6) ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro s
      exact (lintegral_gaussian_pair_le (fun p => triangle s p.1 p.2)
        (measurable_triangle.comp (measurable_const.prodMk measurable_id)) b ha hc).trans_eq
          (congrArg (ENNReal.ofReal ((2*Real.pi*a*c)⁻¹) * ·) (lintegral_triangle s))
    _ = _ := by
      have he (s : ℝ) : (max (3*s) 0)^3/6 = (9/2:ℝ)*(max s 0)^3 := by
        rw [show max (3*s) 0 = 3*max s 0 by
          by_cases hs : 0 ≤ s
          · rw [max_eq_left hs, max_eq_left (mul_nonneg (by norm_num) hs)]
          · rw [max_eq_right (le_of_not_ge hs), max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hs)), mul_zero]]
        ring
      rw [lintegral_const_mul _ hm]
      simp_rw [he, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/2)]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_pos_cube_gaussian,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

end GaussianPropeller.PairIntegral

namespace GaussianPropeller.PairIntegral

lemma integral_le_of_lintegral_ofReal_le {X : Type uX} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal b) : ∫ x, f x ∂μ ≤ b := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_ofReal hb] at hh
  linarith only [hh, ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ)]

end GaussianPropeller.PairIntegral

end OAI
end PairIntegralSec

-- ===== PairBounds =====
section PairBoundsSec

namespace OAI

universe uE

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianPropeller.PairGeometry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma orthonormal_triple_of_gram_pos (e u v : E) (he : ‖e‖ = 1)
    (heu : ⟪e,u⟫ = 0) (hev : ⟪e,v⟫ = 0)
    (hd : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2) :
    ∃ (f : Fin 3 → E) (a b c : ℝ), Orthonormal ℝ f ∧
      f 0 = e ∧ 0 < a ∧ 0 < c ∧ u = a • f 1 ∧ v = b • f 1 + c • f 2 ∧
      (a*c)^2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hd
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let p : E := ‖u‖⁻¹ • u
  have hp : ‖p‖ = 1 := by simp [p, norm_smul, ha.ne']
  have hu' : u = ‖u‖ • p := by simp [p, smul_smul, ha.ne']
  have hep : ⟪e,p⟫ = 0 := by simp [p, inner_smul_right, heu]
  let b : ℝ := ⟪p,v⟫
  let w : E := v-b • p
  have hpw : ⟪p,w⟫ = 0 := by
    simp [w, b, inner_sub_right, inner_smul_right, hp]
  have hew : ⟪e,w⟫ = 0 := by simp [w, inner_sub_right, inner_smul_right, hev, hep]
  have hd' : ‖u‖^2*‖w‖^2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
    have h : ‖w‖^2 = ‖v‖^2-b^2 := by
      rw [show w = v-b • p from rfl, norm_sub_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hp, one_pow, mul_one, inner_smul_right,
        real_inner_comm p v]
      dsimp [b]
      ring
    rw [h, hu', inner_smul_left, starRingEnd_apply, star_trivial]
    change _ = ‖‖u‖ • p‖^2 * ‖v‖^2 - (‖u‖ * b)^2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hp, mul_one]
    ring
  have hw : w ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hd'
    linarith only [hd, hd']
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let q : E := ‖w‖⁻¹ • w
  have hq : ‖q‖ = 1 := by simp [q, norm_smul, hc.ne']
  have hw' : w = ‖w‖ • q := by simp [q, smul_smul, hc.ne']
  have hpq : ⟪p,q⟫ = 0 := by simp [q, inner_smul_right, hpw]
  have heq : ⟪e,q⟫ = 0 := by simp [q, inner_smul_right, hew]
  refine ⟨![e,p,q], ‖u‖, b, ‖w‖, ?_, rfl, ha, hc, hu', ?_, ?_⟩
  · constructor
    · intro i
      fin_cases i <;> simpa using (by assumption : ‖_‖ = 1)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact hep
        | exact heq
        | exact hpq
        | exact (real_inner_comm e p).trans hep
        | exact (real_inner_comm e q).trans heq
        | exact (real_inner_comm p q).trans hpq
  · change v = b • p + ‖w‖ • q
    rw [← hw']
    dsimp [w]
    module
  · rw [mul_pow]
    exact hd'

end GaussianPropeller.PairGeometry

namespace GaussianPropeller.Pair

open GaussianPropeller.Analytic GaussianPropeller.PairIntegral GaussianPropeller.PairGeometry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma triangle_inner_bound (e u v : E) (he : ‖e‖ = 1)
    (heu : ⟪e,u⟫ = 0) (hev : ⟪e,v⟫ = 0)
    (hd : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2) :
    ∫⁻ x, triangle ⟪e,x⟫ ⟪u,x⟫ ⟪v,x⟫ ∂stdGaussian E ≤
      ENNReal.ofReal (9/(2*Real.pi*Real.sqrt (2*Real.pi)*
        Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2))) := by
  obtain ⟨f,a,b,c,hf,he',ha,hc,hu,hv,hd'⟩ := orthonormal_triple_of_gram_pos e u v he heu hev hd
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => triangle p.1 (a*p.2.1) (b*p.2.1+c*p.2.2)) :=
    measurable_triangle.comp (show Measurable (fun p : ℝ × ℝ × ℝ =>
      (p.1, a*p.2.1, b*p.2.1+c*p.2.2)) from by fun_prop)
  have hs : Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2) = a*c := by
    rw [← hd', Real.sqrt_sq (mul_nonneg ha.le hc.le)]
  have hfun (x : E) : triangle ⟪e,x⟫ ⟪u,x⟫ ⟪v,x⟫ =
      triangle ⟪f 0,x⟫ (a*⟪f 1,x⟫) (b*⟪f 1,x⟫+c*⟪f 2,x⟫) := by
    rw [← he', hu, hv]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
  calc
    _ = ∫⁻ t : ℝ, (∫⁻ w : ℝ, (∫⁻ y : ℝ, triangle t (a*w) (b*w+c*y)
        ∂gaussianReal 0 1) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
      simp_rw [hfun]
      exact lintegral_orthonormal_triple f hf _ hm
    _ ≤ ENNReal.ofReal (9/(2*Real.pi*Real.sqrt (2*Real.pi)*a*c)) :=
      lintegral_triangle_gaussian b ha hc
    _ = _ := by
      rw [hs]
      congr 1
      congr 1
      ring

lemma setIntegral_inner_le_triangle (K : Set E) (hK : MeasurableSet K)
    (e u v : E) (he : ‖e‖ = 1) (heu : ⟪e,u⟫ = 0) (hev : ⟪e,v⟫ = 0)
    (hd : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2)
    (huK : ∀ x ∈ K, ⟪u,x⟫ ≤ ⟪e,x⟫) (hvK : ∀ x ∈ K, ⟪v,x⟫ ≤ ⟪e,x⟫)
    (hu0 : ∫ x in K, ⟪u,x⟫ ∂stdGaussian E = 0)
    (hv0 : ∫ x in K, ⟪v,x⟫ ∂stdGaussian E = 0) :
    ∫ x in K, ⟪e,x⟫ ∂stdGaussian E ≤
      9/(2*Real.pi*Real.sqrt (2*Real.pi)*Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2)) := by
  let f : E → ℝ := K.indicator (fun x => ⟪e,x⟫+⟪u,x⟫+⟪v,x⟫)
  have hi (w : E) : Integrable (fun x => ⟪w,x⟫) (stdGaussian E) :=
    IsGaussian.integrable_dual _ (InnerProductSpace.toDual ℝ E w)
  have hfi : Integrable f (stdGaussian E) := ((hi e).add (hi u) |>.add (hi v)).indicator hK
  have hfint : ∫ x, f x ∂stdGaussian E = ∫ x in K, ⟪e,x⟫ ∂stdGaussian E := by
    rw [show f = K.indicator (fun x => ⟪e,x⟫+⟪u,x⟫+⟪v,x⟫) from rfl,
      integral_indicator hK, integral_add (f := fun x => ⟪e,x⟫+⟪u,x⟫)
        ((hi e).integrableOn.add (hi u).integrableOn) (hi v).integrableOn,
      integral_add (hi e).integrableOn (hi u).integrableOn, hu0, hv0]
    ring
  rw [← hfint]
  apply integral_le_of_lintegral_ofReal_le hfi (by positivity)
  apply le_trans _ (triangle_inner_bound e u v he heu hev hd)
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ K
  · simp only [f, Set.indicator_of_mem hx, triangle, if_pos (huK x hx), if_pos (hvK x hx)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · simp only [f, Set.indicator_of_notMem hx, ENNReal.ofReal_zero, zero_le]

end GaussianPropeller.Pair

namespace GaussianPropeller.Pair

open GaussianPropeller.Analytic GaussianPropeller.PairIntegral

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integral_inner_eq_inner_integral (K : Set E) (w : E) :
    ∫ x in K, ⟪w,x⟫ ∂stdGaussian E = ⟪w, ∫ x in K, x ∂stdGaussian E⟫ := by
  exact (InnerProductSpace.toDual ℝ E w).integral_comp_comm
    IsGaussian.integrable_id.integrableOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sqrt_gram_smul {u v : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (‖a • u‖^2*‖b • v‖^2-⟪a • u,b • v⟫^2) =
      a*b*Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [show (a*‖u‖)^2*(b*‖v‖)^2-(b*(a*⟪u,v⟫))^2 =
    (a*b)^2*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg ha hb)]

lemma centroid_residual_pair (K : Set E) (hK : MeasurableSet K)
    (z r s : E) (hz : z ≠ 0) (hzK : ∫ x in K, x ∂stdGaussian E = z)
    (hzr : ⟪z,r⟫ = 0) (hzs : ⟪z,s⟫ = 0)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hrK : ∀ x ∈ K, ⟪r,x⟫ ≤ L*⟪z,x⟫)
    (hsK : ∀ x ∈ K, ⟪s,x⟫ ≤ M*⟪z,x⟫)
    (hd : 0 < ‖r‖^2*‖s‖^2-⟪r,s⟫^2) :
    Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) ≤
      9*‖z‖*L*M/(2*Real.pi*Real.sqrt (2*Real.pi)) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let e := ‖z‖⁻¹ • z
  let u := (L*‖z‖)⁻¹ • r
  let v := (M*‖z‖)⁻¹ • s
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hn.ne']
  have heu : ⟪e,u⟫ = 0 := by simp [e,u,inner_smul_left,inner_smul_right,hzr]
  have hev : ⟪e,v⟫ = 0 := by simp [e,v,inner_smul_left,inner_smul_right,hzs]
  have huv : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
    dsimp [u,v]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hL hn)),
      abs_of_pos (inv_pos.mpr (mul_pos hM hn)), inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    nlinarith only [mul_pos (sq_pos_of_pos (inv_pos.mpr (mul_pos hL hn)))
      (mul_pos (sq_pos_of_pos (inv_pos.mpr (mul_pos hM hn))) hd)]
  have huK (x : E) (hx : x ∈ K) : ⟪u,x⟫ ≤ ⟪e,x⟫ := by
    simp only [u,e,inner_smul_left,starRingEnd_apply,star_trivial]
    have hh := mul_le_mul_of_nonneg_left (hrK x hx) (inv_nonneg.mpr (mul_pos hL hn).le)
    calc
      _ ≤ (L*‖z‖)⁻¹*(L*⟪z,x⟫) := hh
      _ = _ := by field_simp
  have hvK (x : E) (hx : x ∈ K) : ⟪v,x⟫ ≤ ⟪e,x⟫ := by
    simp only [v,e,inner_smul_left,starRingEnd_apply,star_trivial]
    have hh := mul_le_mul_of_nonneg_left (hsK x hx) (inv_nonneg.mpr (mul_pos hM hn).le)
    calc
      _ ≤ (M*‖z‖)⁻¹*(M*⟪z,x⟫) := hh
      _ = _ := by field_simp
  have hu0 : ∫ x in K, ⟪u,x⟫ ∂stdGaussian E = 0 := by
    rw [integral_inner_eq_inner_integral, hzK]
    simp only [u, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm z r, hzr, mul_zero]
  have hv0 : ∫ x in K, ⟪v,x⟫ ∂stdGaussian E = 0 := by
    rw [integral_inner_eq_inner_integral, hzK]
    simp only [v, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm z s, hzs, mul_zero]
  have heK : ∫ x in K, ⟪e,x⟫ ∂stdGaussian E = ‖z‖ := by
    rw [integral_inner_eq_inner_integral, hzK]
    simp only [e,inner_smul_left,starRingEnd_apply,star_trivial,real_inner_self_eq_norm_sq]
    field_simp
  have hh := setIntegral_inner_le_triangle K hK e u v he heu hev huv huK hvK hu0 hv0
  rw [heK] at hh
  have hsqrt : Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2) =
      (L*‖z‖)⁻¹*(M*‖z‖)⁻¹*Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) :=
    sqrt_gram_smul (by positivity) (by positivity)
  rw [hsqrt] at hh
  have hp : 0 < Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) := Real.sqrt_pos.mpr hd
  have hc : 0 < 2*Real.pi*Real.sqrt (2*Real.pi) := by positivity
  have hh' := (le_div_iff₀ (show 0 < 2*Real.pi*Real.sqrt (2*Real.pi)*
      ((L*‖z‖)⁻¹*(M*‖z‖)⁻¹*Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2)) by positivity)).mp hh
  apply (le_div_iff₀ hc).mpr
  have := mul_le_mul_of_nonneg_right hh' (show 0 ≤ ‖z‖*L*M by positivity)
  convert this using 1 <;> field_simp

end GaussianPropeller.Pair

end OAI
end PairBoundsSec


-- ===== ResidualBounds =====
section ResidualBoundsSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianPropeller.Reduction

open scoped RealInnerProductSpace

variable {d k : ℕ} [NeZero k]

omit [NeZero k] in
@[simp] theorem mem_activeLabels (A : Fin k → Set (Space d)) (i : Fin k) :
    i ∈ activeLabels A ↔ gaussian d (A i) ≠ 0 := by
  classical
  simp [activeLabels]

omit [NeZero k] in

theorem sum_active_centroid {A : Fin k → Set (Space d)} (hA : IsPartition A) :
    ∑ i : activeLabels A, centroid (A i) = 0 := by
  classical
  rw [Finset.sum_coe_sort (activeLabels A) (fun i => centroid (A i))]
  have he : ∑ i ∈ activeLabels A, centroid (A i) = ∑ i, centroid (A i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact centroid_eq_zero_of_null (by simpa only [mem_activeLabels, not_not] using hi)
  rw [he, sum_centroid_eq_zero hA]

omit [NeZero k] in
theorem active_centroids_obtuse {A : Fin k → Set (Space d)} (hA : MinimalOptimal A) :
    Pairwise (fun i j : activeLabels A => ⟪centroid (A i), centroid (A j)⟫ < 0) := by
  intro i j hij
  exact negative_inner_of_minimal hA (fun hh => hij (Subtype.ext hh))
    ((mem_activeLabels A i).mp i.property) ((mem_activeLabels A j).mp j.property)

omit [NeZero k] in

theorem active_centroid_rank {A : Fin k → Set (Space d)} (hA : MinimalOptimal A)
    (i : activeLabels A) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : activeLabels A => centroid (A j)))) =
      activeCount A - 1 := by
  classical
  simpa only [Fintype.card_coe, activeCount] using GaussianPropeller.Gram.finrank_span
    (fun j : activeLabels A => centroid (A j)) (active_centroids_obtuse hA)
    (sum_active_centroid hA.1.1) i

theorem centroid_closedCell {A : Fin k → Set (Space d)} (hA : MinimalOptimal A)
    (hpos : 0 < value A) {i : Fin k} (hi : gaussian d (A i) ≠ 0) :
    centroid (closedCell (fun j => centroid (A j)) i) = centroid (A i) := by
  exact setIntegral_congr_set (active_eq_closedCell_ae hA hpos hi).symm

noncomputable def residualCoefficient (z y : Space d) : ℝ := -⟪z,y⟫ / ‖z‖^2
noncomputable def residualVector (z y : Space d) : Space d := y + residualCoefficient z y • z

omit [NeZero k] in
theorem residual_orthogonal {z y : Space d} (hz : z ≠ 0) :
    ⟪z,residualVector z y⟫ = 0 := by
  simp only [residualVector, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    residualCoefficient]
  field_simp
  ring

omit [NeZero k] in
theorem residualCoefficient_pos {z y : Space d} (h : ⟪z,y⟫ < 0) :
    0 < residualCoefficient z y := by
  have hz : z ≠ 0 := by intro hz; simp [hz] at h
  exact div_pos (neg_pos.mpr h) (sq_pos_of_pos (norm_pos_iff.mpr hz))

theorem minimal_residual_pair {A : Fin k → Set (Space d)} (hA : MinimalOptimal A)
    (hpos : 0 < value A) {i j l : Fin k}
    (hi : gaussian d (A i) ≠ 0) (hj : gaussian d (A j) ≠ 0)
    (hl : gaussian d (A l) ≠ 0) (hij : i ≠ j) (hil : i ≠ l) :
    let z := centroid (A i)
    let r := residualVector z (centroid (A j))
    let s := residualVector z (centroid (A l))
    Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) ≤
      9*‖z‖*(1+residualCoefficient z (centroid (A j)))*
        (1+residualCoefficient z (centroid (A l)))/(2*Real.pi*Real.sqrt (2*Real.pi)) := by
  dsimp only
  let z := centroid (A i)
  let r := residualVector z (centroid (A j))
  let s := residualVector z (centroid (A l))
  let a := residualCoefficient z (centroid (A j))
  let b := residualCoefficient z (centroid (A l))
  have ha : 0 < a := residualCoefficient_pos (negative_inner_of_minimal hA hij hi hj)
  have hb : 0 < b := residualCoefficient_pos (negative_inner_of_minimal hA hil hi hl)
  have hz : z ≠ 0 := active_centroid_ne_zero hA hpos hi
  change Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) ≤
    9*‖z‖*(1+a)*(1+b)/(2*Real.pi*Real.sqrt (2*Real.pi))
  by_cases hd : 0 < ‖r‖^2*‖s‖^2-⟪r,s⟫^2
  · apply GaussianPropeller.Pair.centroid_residual_pair
      (closedCell (fun j => centroid (A j)) i) (measurableSet_closedCell _ _)
      z r s hz (centroid_closedCell hA hpos hi)
      (residual_orthogonal hz) (residual_orthogonal hz)
      (by linarith : 0 < 1+a) (by linarith : 0 < 1+b) ?_ ?_ hd
    · intro x hx
      have hh := hx j
      change ⟪centroid (A j),x⟫ ≤ ⟪z,x⟫ at hh
      simp only [r,residualVector,inner_add_left,inner_smul_left,starRingEnd_apply,star_trivial]
      change ⟪centroid (A j),x⟫+a*⟪z,x⟫ ≤ (1+a)*⟪z,x⟫
      linarith
    · intro x hx
      have hh := hx l
      change ⟪centroid (A l),x⟫ ≤ ⟪z,x⟫ at hh
      simp only [s,residualVector,inner_add_left,inner_smul_left,starRingEnd_apply,star_trivial]
      change ⟪centroid (A l),x⟫+b*⟪z,x⟫ ≤ (1+b)*⟪z,x⟫
      linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hd)]
    positivity

end GaussianPropeller.Reduction

end OAI
end ResidualBoundsSec

-- ===== SpanReduction =====
section SpanReductionSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianPropeller.Reduction

open scoped RealInnerProductSpace

lemma sqrt_value_lower {C : ℝ} (hC : 9/(8*Real.pi) < C) :
    3/(2*Real.sqrt (2*Real.pi)) < Real.sqrt C := by
  have hCp : 0 < C := (by positivity : (0:ℝ) < 9/(8*Real.pi)).trans hC
  have hs : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hs2 : (Real.sqrt (2*Real.pi))^2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  have hrel : (3/(2*Real.sqrt (2*Real.pi)))^2 = 9/(8*Real.pi) := by
    rw [div_pow, mul_pow, hs2]
    ring
  have ht2 := Real.sq_sqrt hCp.le
  have hn : 0 ≤ 3/(2*Real.sqrt (2*Real.pi)) := by positivity
  nlinarith only [hrel,hC,ht2,Real.sqrt_nonneg C]

lemma normalize_pair_constant {C z L M D : ℝ} (hC : 9/(8*Real.pi) < C)
    (hz : 0 ≤ z) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hD : D ≤ 9*z*L*M/(2*Real.pi*Real.sqrt (2*Real.pi))) :
    (Real.sqrt C)⁻¹*(Real.sqrt C)⁻¹*D ≤ (3/Real.pi)*(z/Real.sqrt C)*L*M := by
  have hCp : 0 < C := (by positivity : (0:ℝ) < 9/(8*Real.pi)).trans hC
  have ht : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCp
  have hq : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hp : 0 < Real.pi := Real.pi_pos
  have hh := le_of_lt (sqrt_value_lower hC)
  have hh' : 3 ≤ Real.sqrt C*(2*Real.sqrt (2*Real.pi)) := (div_le_iff₀ (by positivity)).mp hh
  have hb : 9/(2*Real.pi*Real.sqrt (2*Real.pi)) ≤ (3/Real.pi)*Real.sqrt C := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      9 ≤ 3*(Real.sqrt C*(2*Real.sqrt (2*Real.pi))) := by linarith only [hh']
      _ = _ := by field_simp
  have hDb : D ≤ (3/Real.pi)*Real.sqrt C*z*L*M := by
    calc
      D ≤ (9/(2*Real.pi*Real.sqrt (2*Real.pi)))*z*L*M := by
        convert hD using 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hz) hL) hM
  have hm := mul_le_mul_of_nonneg_left hDb
    (show 0 ≤ (Real.sqrt C)⁻¹*(Real.sqrt C)⁻¹ by positivity)
  apply hm.trans_eq
  have hCp : 0 < C := (by positivity : (0:ℝ) < 9/(8*Real.pi)).trans hC
  have ht : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hCp)
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp

variable {d k : ℕ} [NeZero k]

theorem minimal_normalized_pair {A : Fin k → Set (Space d)} (hA : MinimalOptimal A)
    (hC : 9/(8*Real.pi) < value A) {i j l : Fin k}
    (hi : gaussian d (A i) ≠ 0) (hj : gaussian d (A j) ≠ 0)
    (hl : gaussian d (A l) ≠ 0) (hij : i ≠ j) (hil : i ≠ l) :
    let z := centroid (A i)
    let r := (Real.sqrt (value A))⁻¹ • residualVector z (centroid (A j))
    let s := (Real.sqrt (value A))⁻¹ • residualVector z (centroid (A l))
    Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) ≤
      (3/Real.pi)*(‖z‖/Real.sqrt (value A))*(1+residualCoefficient z (centroid (A j)))*
        (1+residualCoefficient z (centroid (A l))) := by
  dsimp only
  rw [GaussianPropeller.Pair.sqrt_gram_smul (by positivity) (by positivity)]
  apply normalize_pair_constant hC (norm_nonneg _)
    (le_of_lt (lt_trans (by norm_num : (0:ℝ)<1) (lt_add_of_pos_right _
      (residualCoefficient_pos (negative_inner_of_minimal hA hij hi hj)))))
    (le_of_lt (lt_trans (by norm_num : (0:ℝ)<1) (lt_add_of_pos_right _
      (residualCoefficient_pos (negative_inner_of_minimal hA hil hi hl)))))
  exact minimal_residual_pair hA ((by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC) hi hj hl hij hil

omit [NeZero k] in
theorem sum_cell_probability {A : Fin k → Set (Space d)} (hA : IsPartition A) :
    ∑ i, (gaussian d).real (A i) = 1 := by
  let : IsProbabilityMeasure (gaussian d) := by unfold gaussian; infer_instance
  have hsum := integral_congr_ae (sum_indicator_eq hA (fun _ => (1:ℝ)))
  rw [integral_finsetSum] at hsum
  · simpa only [integral_indicator_const (1:ℝ) (hA.1 _), smul_eq_mul, mul_one,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hsum
  · intro i _
    exact (integrable_const (1:ℝ)).indicator (hA.1 i)

omit [NeZero k] in
theorem sum_active_probability {A : Fin k → Set (Space d)} (hA : IsPartition A) :
    ∑ i : activeLabels A, (gaussian d).real (A i) = 1 := by
  classical
  rw [Finset.sum_coe_sort (activeLabels A) (fun i => (gaussian d).real (A i))]
  have he : ∑ i ∈ activeLabels A, (gaussian d).real (A i) = ∑ i, (gaussian d).real (A i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz : gaussian d (A i) = 0 := by simpa only [mem_activeLabels, not_not] using hi
    simp [measureReal_def,hz]
  rw [he,sum_cell_probability hA]

omit [NeZero k] in
theorem sum_active_norm_sq (A : Fin k → Set (Space d)) :
    ∑ i : activeLabels A, ‖centroid (A i)‖^2 = value A := by
  classical
  rw [Finset.sum_coe_sort (activeLabels A) (fun i => ‖centroid (A i)‖^2)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : gaussian d (A i) = 0 := by simpa only [mem_activeLabels, not_not] using hi
  simp [centroid_eq_zero_of_null hz]

omit [NeZero k] in
theorem sum_active_radius_sq (A : Fin k → Set (Space d)) (hpos : 0 < value A) :
    ∑ i : activeLabels A, (‖centroid (A i)‖/Real.sqrt (value A))^2 = 1 := by
  simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div, sum_active_norm_sq]
  exact div_self hpos.ne'

end GaussianPropeller.Reduction

end OAI
end SpanReductionSec

-- ===== Polar =====
section PolarSec

namespace OAI

universe uι

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

open Metric
namespace GaussianPropeller.Polar
open Translation

variable {ι : Type uι} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "S" => sphere (0 : E) 1
local notation "V" => (volume : Measure E)

lemma integral_volume_polar (f : E → ℝ) :
    ∫ x, f x = ∫ p : S × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
      ∂(V).toSphere.prod (Measure.volumeIoiPow (Fintype.card ι - 1)) := by
  have hh := (V).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (homeomorphUnitSphereProd E).measurableEmbedding
    (fun p => f ((homeomorphUnitSphereProd E).symm p).val)
  simp only [Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
    finrank_euclideanSpace] at hh
  rw [integral_subtype_comap (measurableSet_singleton (0:E)).compl,
    restrict_compl_singleton] at hh
  exact hh

lemma integral_stdGaussian_polar (f : E → ℝ) :
    ∫ x, f x ∂stdGaussian E = (Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card ι *
      ∫ p : S × Ioi (0 : ℝ), Real.exp (-p.2.1^2/2) * f (p.2.1 • p.1.1)
        ∂(V).toSphere.prod (Measure.volumeIoiPow (Fintype.card ι - 1)) := by
  rw [stdGaussian_density]
  simp_rw [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul measurable_stdDensity.real_toNNReal]
  have heq : (fun x : E => (stdDensity x).toNNReal • f x) =
      fun x => stdDensity x * f x := by
    funext x
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (stdDensity_pos x).le, smul_eq_mul]
  rw [heq, integral_volume_polar, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [stdDensity_eq]
  have hn : ‖p.2.1 • p.1.1‖ = p.2.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2,
      mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
  rw [hn]
  ring

lemma integral_volumeIoiPow (d : ℕ) (g : ℝ → ℝ) :
    (∫ r : Ioi (0:ℝ), g r.1 ∂Measure.volumeIoiPow d) =
      ∫ r in Ioi (0:ℝ), r^d * g r := by
  rw [Measure.volumeIoiPow]
  simp_rw [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const d).real_toNNReal]
  have heq : (fun r : Ioi (0:ℝ) => (r.1^d).toNNReal • g r.1) =
      fun r => r.1^d * g r.1 := by
    funext r
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.le d), smul_eq_mul]
  rw [heq]
  exact integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r^d * g r)

lemma integral_homogeneous (f : E → ℝ) (q : ℕ)
    (hf : ∀ (r : ℝ), 0 < r → ∀ x, f (r • x) = r^q * f x) :
    ∫ x, f x ∂stdGaussian E =
      ((Real.sqrt (2*Real.pi))⁻¹ ^ Fintype.card ι *
      ∫ r in Ioi (0:ℝ), r^(Fintype.card ι - 1 + q) * Real.exp (-r^2/2)) *
      ∫ θ : S, f θ.1 ∂(V).toSphere := by
  rw [integral_stdGaussian_polar]
  have heq : (fun p : S × Ioi (0:ℝ) => Real.exp (-p.2.1^2/2) * f (p.2.1 • p.1.1)) =
      fun p => f p.1.1 * (p.2.1^q * Real.exp (-p.2.1^2/2)) := by
    funext p
    rw [hf _ p.2.2]
    ring
  rw [heq, integral_prod_mul (fun θ : S => f θ.1)
    (fun r : Ioi (0:ℝ) => r.1^q * Real.exp (-r.1^2/2)), integral_volumeIoiPow (Fintype.card ι - 1)
      (fun r : ℝ => r^q * Real.exp (-r^2/2))]
  have heq' : (fun r : ℝ => r^(Fintype.card ι-1) * (r^q * Real.exp (-r^2/2))) =
      fun r => r^(Fintype.card ι-1+q) * Real.exp (-r^2/2) := by
    funext r
    rw [pow_add]
    ring
  rw [heq']
  ring

end GaussianPropeller.Polar

namespace GaussianPropeller.Polar
open Real
noncomputable def radial (n : ℕ) (b : ℝ) : ℝ := ∫ r in Ioi (0:ℝ), r^n * exp (-b*r^2)

lemma radial_eq (n : ℕ) {b : ℝ} (hb : 0<b) :
    radial n b = b ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by
  have hh := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=n) (b:=b)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hb
  simpa only [Real.rpow_natCast, Real.rpow_two, neg_mul, radial] using hh

lemma radial_integrable (n : ℕ) {b : ℝ} (hb : 0<b) :
    IntegrableOn (fun r : ℝ => r^n*exp (-b*r^2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s:=(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  simpa only [Real.rpow_natCast] using h

lemma radial_pos (n : ℕ) {b : ℝ} (hb : 0<b) : 0<radial n b := by
  rw [radial_eq n hb]
  exact mul_pos (mul_pos (rpow_pos_of_pos hb _) (by norm_num))
    (Gamma_pos_of_pos (by positivity))

lemma radial_scale (n : ℕ) {b : ℝ} (hb : 0<b) :
    radial n b = (sqrt (2*b))⁻¹ ^ (n+1) * radial n (1/2) := by
  have hp : 0<sqrt (2*b) := by positivity
  have hs := sq_sqrt (show 0≤2*b by positivity)
  have hh := integral_comp_mul_left_Ioi (fun r : ℝ => r^n*exp (-(1/2:ℝ)*r^2)) 0 hp
  rw [mul_zero] at hh
  have heq : (fun r : ℝ => (sqrt (2*b)*r)^n * exp (-(1/2:ℝ)*(sqrt (2*b)*r)^2)) =
      fun r => sqrt (2*b)^n * (r^n*exp (-b*r^2)) := by
    funext r
    rw [mul_pow, show -(1/2:ℝ)*(sqrt (2*b)*r)^2 = -b*r^2 by rw [mul_pow,hs]; ring]
    ring
  change (∫ r in Ioi (0:ℝ), (sqrt (2*b)*r)^n * exp (-(1/2:ℝ)*(sqrt (2*b)*r)^2)) = _ at hh
  rw [heq, integral_const_mul] at hh
  change sqrt (2*b)^n*radial n b = (sqrt (2*b))⁻¹*radial n (1/2) at hh
  apply (mul_left_cancel₀ (pow_ne_zero n hp.ne'))
  rw [hh, pow_succ, mul_assoc, ← mul_assoc (sqrt (2*b)^n)]
  simp only [inv_pow, mul_inv_cancel₀ (pow_ne_zero n hp.ne'), one_mul]

lemma radial_half_zero : radial 0 (1/2) = sqrt (2*Real.pi)/2 := by
  simpa [radial, sqrt_mul (by norm_num : (0:ℝ)≤2), mul_comm] using integral_gaussian_Ioi (1/2:ℝ)

lemma radial_half_one : radial 1 (1/2) = 1 := by
  rw [radial_eq 1 (by norm_num)]
  norm_num

lemma radial_half_two : radial 2 (1/2) = sqrt (2*Real.pi)/2 := by
  rw [radial_eq 2 (by norm_num)]
  have hg := Gamma_nat_add_one_add_half 0
  norm_num at hg ⊢
  rw [hg]
  rw [show (-((3:ℝ)/2))=-(1+(1/2:ℝ)) by ring, rpow_neg (by norm_num : (0:ℝ)≤1/2),
    rpow_add (by norm_num : (0:ℝ)<1/2), rpow_one, ← sqrt_eq_rpow]
  have h1 := sq_sqrt (by norm_num : (0:ℝ)≤1/2)
  have h2 := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hp1 := sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)
  have hp2 := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have hh : sqrt (1/2:ℝ)*sqrt 2=1 := by rw [← sqrt_mul (by norm_num : (0:ℝ)≤1/2)]; norm_num
  field_simp
  nlinarith only [hh]

lemma radial_half_three : radial 3 (1/2) = 2 := by
  rw [radial_eq 3 (by norm_num)]
  norm_num [Gamma_nat_eq_factorial, rpow_neg, rpow_natCast]

lemma radial_half_four : radial 4 (1/2) = 3*sqrt (2*Real.pi)/2 := by
  have h2 := radial_half_two
  rw [radial_eq 2 (by norm_num)] at h2
  rw [radial_eq 4 (by norm_num)]
  have hg := Gamma_add_one (s:=(3/2:ℝ)) (by norm_num)
  norm_num at hg h2 ⊢
  rw [hg]
  have he : (1/2:ℝ)^(-((5:ℝ)/2)) = 2*(1/2:ℝ)^(-((3:ℝ)/2)) := by
    rw [show (-((5:ℝ)/2))=-(1:ℝ)+(-((3:ℝ)/2)) by ring, rpow_add (by norm_num : (0:ℝ)<1/2)]
    norm_num
  rw [he]
  nlinarith only [h2]

variable {ι : Type uι} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "S" => Metric.sphere (0:E) 1

lemma integral_radial (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ ∂stdGaussian E =
      ((sqrt (2*Real.pi))⁻¹ ^ Fintype.card ι * ∫ _ : S, (1:ℝ) ∂(volume : Measure E).toSphere) *
      ∫ r in Ioi (0:ℝ), r^(Fintype.card ι-1)*exp (-r^2/2)*f r := by
  rw [integral_stdGaussian_polar]
  have heq : (fun p : S × Ioi (0:ℝ) => exp (-p.2.1^2/2)*f ‖p.2.1•p.1.1‖) =
      fun p => (1:ℝ)*(exp (-p.2.1^2/2)*f p.2.1) := by
    funext p
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0<p.2.1 from p.2.2),
      mem_sphere_zero_iff_norm.mp p.1.2]
  rw [heq, integral_prod_mul (fun θ : S => (1:ℝ))
    (fun r : Ioi (0:ℝ) => exp (-r.1^2/2)*f r.1), integral_volumeIoiPow (Fintype.card ι-1) (fun r => exp (-r^2/2)*f r)]
  simp_rw [mul_assoc]

lemma integral_radial_normalized (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ ∂stdGaussian E =
      (∫ r in Ioi (0:ℝ), r^(Fintype.card ι-1)*exp (-r^2/2)*f r) /
      radial (Fintype.card ι-1) (1/2) := by
  have h1 := integral_radial (ι:=ι) (fun _ => (1:ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  have hi : (∫ r in Ioi (0:ℝ), r^(Fintype.card ι-1)*exp (-r^2/2)) = radial (Fintype.card ι-1) (1/2) := by
    unfold radial
    congr 1; funext r; congr 2; ring
  rw [hi] at h1
  rw [integral_radial]
  rw [← one_div_mul_eq_div]
  congr 1
  apply (eq_div_iff (radial_pos _ (by norm_num)).ne').mpr
  simpa using h1.symm

lemma integral_norm_pow_exp (q : ℕ) {a : ℝ} (_ha : 0≤a) :
    ∫ x : E, ‖x‖^q*exp (-a*‖x‖^2) ∂stdGaussian E =
      radial (Fintype.card ι-1+q) (a+1/2)/radial (Fintype.card ι-1) (1/2) := by
  rw [integral_radial_normalized (fun r => r^q*exp (-a*r^2))]
  congr 1
  unfold radial
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [pow_add]
  rw [show r^(Fintype.card ι-1)*exp (-r^2/2)*(r^q*exp (-a*r^2)) =
    r^(Fintype.card ι-1)*r^q*(exp (-r^2/2)*exp (-a*r^2)) by ring, ← exp_add]
  congr 2
  ring

lemma integral_norm (hd : Fintype.card ι = 3) :
    ∫ x : E, ‖x‖ ∂stdGaussian E = 4/sqrt (2*Real.pi) := by
  have h := integral_norm_pow_exp (ι:=ι) 1 (a:=0) (by norm_num)
  convert h using 1 <;> simp only [hd, zero_add, neg_zero, zero_mul, exp_zero, mul_one, pow_one,
    show (3-1+1:ℕ)=3 by decide, show (3-1:ℕ)=2 by decide,
    radial_half_three,radial_half_two]
  ring

end GaussianPropeller.Polar

end OAI
end PolarSec

-- ===== CapIntegral =====
section CapIntegralSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric

namespace GaussianPropeller.Cap
open OneCell ProbabilityBounds Polar
open scoped Topology

lemma p_eq_integral_indicator (a : ℝ) :
    p a = ∫ x : ℝ, (Ioi a).indicator (fun _ => (1:ℝ)) x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_std]
  have he : (fun x : ℝ => (Ioi a).indicator (fun _ => (1:ℝ)) x*density x) =
      (Ioi a).indicator density := by
    funext x
    by_cases hx : x∈Ioi a <;> simp [hx]
  rw [he,integral_indicator measurableSet_Ioi]
  rfl

lemma p_le_one (a : ℝ) : p a ≤ 1 := by
  rw [p_eq_integral_indicator, integral_indicator measurableSet_Ioi, setIntegral_const,
    smul_eq_mul, mul_one]
  exact measureReal_le_one

lemma density_le_one (a : ℝ) : density a ≤ 1 := by
  unfold density
  rw [Real.exp_le_one_iff]
  linarith [sq_nonneg a]

variable {n : ℕ}
abbrev CE (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def capP (n : ℕ) (a : ℝ) : ℝ := ∫ y : CE n, p (a*‖y‖) ∂stdGaussian (CE n)
noncomputable def capM (n : ℕ) (a : ℝ) : ℝ := gaussianConst * ∫ y : CE n, density (a*‖y‖) ∂stdGaussian (CE n)

lemma integrable_p_norm (a : ℝ) : Integrable (fun y : CE n => p (a*‖y‖)) (stdGaussian (CE n)) := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    (((continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_p x).continuousAt)).comp (by fun_prop)).aestronglyMeasurable)
  filter_upwards [] with y
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs,abs_of_pos (p_pos _)]
  exact p_le_one _

lemma capP_zero (n : ℕ) : capP n 0 = 1/2 := by
  simp [capP,p,tail_zero]

lemma hasDerivAt_capP (a : ℝ) : HasDerivAt (capP n)
    (-gaussianConst * ∫ y : CE n, ‖y‖*density (a*‖y‖) ∂stdGaussian (CE n)) a := by
  have hc : 0 < gaussianConst := by dsimp [gaussianConst]; positivity
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=univ)
    (bound:= fun y : CE n => gaussianConst*‖y‖)
    (F:= fun s y => p (s*‖y‖))
    (F':=fun s y => -gaussianConst*(‖y‖*density (s*‖y‖)))
    (by simp : univ ∈ 𝓝 a)
    (Filter.Eventually.of_forall (fun s => (integrable_p_norm s).aestronglyMeasurable))
    (integrable_p_norm a)
    (by unfold density; fun_prop : AEStronglyMeasurable (fun y : CE n => -gaussianConst*(‖y‖*density (a*‖y‖))) (stdGaussian (CE n)))
    (by
      filter_upwards [] with y
      intro s _
      simp only [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos hc,abs_of_nonneg (norm_nonneg y),abs_of_pos (show 0 < density (s*‖y‖) from Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [density_le_one (s*‖y‖),norm_nonneg y] :
        ‖y‖*density (s*‖y‖) ≤ ‖y‖) hc.le)
    (IsGaussian.integrable_id.norm.const_mul gaussianConst)
    (by
      filter_upwards [] with y
      intro s _
      convert (hasDerivAt_p (s*‖y‖)).comp s ((hasDerivAt_id s).mul_const ‖y‖) using 1 <;> first | rfl | ring)
  have hd2 := hd.2
  rw [integral_const_mul] at hd2
  exact hd2

lemma capM_eq (hn : 0<n) (a : ℝ) :
    capM n a = gaussianConst * (Real.sqrt (1+a^2))⁻¹^n := by
  let : NeZero n := ⟨by omega⟩
  have hh := integral_norm_pow_exp (ι:=Fin n) 0 (a:=a^2/2) (by positivity)
  have hs := radial_scale (n-1) (b:=a^2/2+1/2) (by positivity)
  simp only [Fintype.card_fin, add_zero, pow_zero, one_mul] at hh
  unfold capM
  have he : (fun y : CE n => density (a*‖y‖)) = fun y => Real.exp (-(a^2/2)*‖y‖^2) := by
    funext y; unfold density; congr 1; ring
  rw [he,hh,hs,show 2*(a^2/2+1/2)=1+a^2 by ring,
    show n-1+1=n by omega, mul_div_cancel_right₀ _ (radial_pos _ (by norm_num)).ne']

lemma capP_deriv_two (a : ℝ) : HasDerivAt (capP 2)
    (-(1/2:ℝ)*(Real.sqrt (1+a^2))⁻¹^3) a := by
  have hh := integral_norm_pow_exp (ι:=Fin 2) 1 (a:=a^2/2) (by positivity)
  have hs := radial_scale 2 (b:=a^2/2+1/2) (by positivity)
  norm_num only [Fintype.card_fin, Nat.reduceSub, Nat.reduceAdd, pow_one, radial_half_one] at hh
  have hd := hasDerivAt_capP (n:=2) a
  have he : (fun y : CE 2 => ‖y‖*density (a*‖y‖)) = fun y => ‖y‖*Real.exp (-(a^2/2)*‖y‖^2) := by
    funext y; unfold density; congr 2; ring
  rw [he,hh,div_one,hs,show 2*(a^2/2+1/2)=1+a^2 by ring,radial_half_two] at hd
  convert hd using 1
  dsimp [gaussianConst]
  field_simp

lemma capP_two (a : ℝ) : capP 2 a = (1-a/Real.sqrt (1+a^2))/2 := by
  have hp (x : ℝ) : 0 < 1+x^2 := by positivity
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (1-x/Real.sqrt (1+x^2))/2)
      (-(1/2:ℝ)*(Real.sqrt (1+x^2))⁻¹^3) x := by
    convert ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).div
      (((hasDerivAt_pow 2 x).const_add 1).sqrt (hp x).ne') (Real.sqrt_pos.mpr (hp x)).ne')).div_const 2 using 1 <;> first | rfl | (dsimp; field_simp; nlinarith only [Real.sq_sqrt (hp x).le])
  have he := is_const_of_deriv_eq_zero (fun x => ((hasDerivAt_capP (n:=2) x).sub (hd x)).differentiableAt)
  have he' : ∀ x, deriv (fun x => capP 2 x-(1-x/Real.sqrt (1+x^2))/2) x=0 := by
    intro x
    have hx := ((capP_deriv_two x).fun_sub (hd x)).deriv
    rw [sub_self] at hx
    exact hx
  have hg := he he' a 0
  simp only [Pi.sub_apply, capP_zero,zero_div,sub_zero,one_div] at hg
  linarith

end GaussianPropeller.Cap

end OAI
end CapIntegralSec

-- ===== Coordinates =====
section CoordinatesSec

namespace OAI

universe uE

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.Coords
abbrev CS (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def split (n : ℕ) (x : CS (n+1)) : ℝ × CS n :=
  (x 0, WithLp.toLp 2 (fun i => x i.succ))
noncomputable def join (n : ℕ) (y : ℝ × CS n) : CS (n+1) :=
  WithLp.toLp 2 (Fin.cons y.1 y.2.ofLp)

lemma split_join (n : ℕ) (y : ℝ × CS n) : split n (join n y)=y := by
  rcases y with ⟨s,y⟩
  simp [split,join]

lemma join_split (n : ℕ) (x : CS (n+1)) : join n (split n x)=x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [join,split]

lemma continuous_split (n : ℕ) : Continuous (split n) := by
  unfold split
  apply Continuous.prodMk (by fun_prop)
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

lemma continuous_join (n : ℕ) : Continuous (join n) := by
  unfold join
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
  · fun_prop
  · fun_prop

noncomputable def splitEquiv (n : ℕ) : CS (n+1) ≃ᵐ ℝ × CS n where
  toFun := split n
  invFun := join n
  left_inv := join_split n
  right_inv := split_join n
  measurable_toFun := (continuous_split n).measurable
  measurable_invFun := (continuous_join n).measurable

lemma split_measure (n : ℕ) :
    (stdGaussian (CS (n+1))).map (split n) = (gaussianReal 0 1).prod (stdGaussian (CS n)) := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).map_eq
  have he : (split n) ∘ WithLp.toLp 2 =
      (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) := by
    funext x
    rfl
  rw [← map_pi_eq_stdGaussian, Measure.map_map (continuous_split n).measurable
    (PiLp.continuous_toLp 2 _).measurable, he,
    ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),hm,
    ← Measure.map_prod_map _ _ measurable_id (PiLp.continuous_toLp 2 _).measurable,
    Measure.map_id,map_pi_eq_stdGaussian]

lemma measurePreserving_split (n : ℕ) : MeasurePreserving (splitEquiv n)
    (stdGaussian (CS (n+1))) ((gaussianReal 0 1).prod (stdGaussian (CS n))) :=
  ⟨(continuous_split n).measurable,split_measure n⟩

lemma integral_split (n : ℕ) (f : CS (n+1) → ℝ) :
    (∫ x, f x ∂stdGaussian (CS (n+1))) =
      ∫ y, f (join n y) ∂(gaussianReal 0 1).prod (stdGaussian (CS n)) := by
  exact ((measurePreserving_split n).symm.integral_comp (splitEquiv n).symm.measurableEmbedding f).symm

lemma norm_join_sq (n : ℕ) (y : ℝ × CS n) : ‖join n y‖^2 = y.1^2+‖y.2‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,join,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ]

lemma norm_join (n : ℕ) (y : ℝ × CS n) : ‖join n y‖ = Real.sqrt (y.1^2+‖y.2‖^2) := by
  rw [← norm_join_sq,Real.sqrt_sq (norm_nonneg _)]

lemma join_zero (n : ℕ) (y : ℝ × CS n) : join n y 0 = y.1 := by simp [join]

lemma exists_basis_zero {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E=n+1)
    (e : E) (he : ‖e‖=1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ E, b 0=e := by
  have ho : Orthonormal ℝ (({0}:Set (Fin (n+1))).domRestrict (fun _ => e)) := by
    constructor
    · intro i; exact he
    · intro i j hij
      have hi : (i:Fin (n+1))=0 := i.2
      have hj : (j:Fin (n+1))=0 := j.2
      exact (hij (Subtype.ext (hi.trans hj.symm))).elim
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (ι:=Fin (n+1)) (by simpa using hn)
  exact ⟨b,hb 0 (by simp)⟩

end GaussianPropeller.Coords

end OAI
end CoordinatesSec

-- ===== CapBounds =====
section CapBoundsSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.Cap
open Coords OneCell ProbabilityBounds Polar
open scoped Topology
variable {n : ℕ}

noncomputable def coneCap (n : ℕ) (a : ℝ) : Set (CE (n+1)) :=
  {x | a*‖(split n x).2‖ < x 0}

lemma measurableSet_coneCap (n : ℕ) (a : ℝ) : MeasurableSet (coneCap n a) := by
  apply isOpen_lt (by exact continuous_const.mul ((continuous_split n).snd.norm)) (by fun_prop) |>.measurableSet

lemma coneCap_smul (a : ℝ) {r : ℝ} (hr : 0<r) (x : CE (n+1)) :
    r•x∈coneCap n a ↔ x∈coneCap n a := by
  have he : (split n (r•x)).2 = r•(split n x).2 := by ext i; rfl
  simp only [coneCap,mem_ofPred_eq,he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,PiLp.smul_apply,smul_eq_mul]
  rw [← mul_assoc, mul_comm a r, mul_assoc, mul_lt_mul_iff_right₀ hr]

lemma integrable_coord : Integrable (fun x : CE (n+1) => x 0) (stdGaussian (CE (n+1))) := by
  apply Integrable.mono' IsGaussian.integrable_id.norm (by fun_prop)
  filter_upwards [] with x
  exact PiLp.norm_apply_le x 0

lemma tail_first_gaussian (a : ℝ) : ∫ x in Ioi a, x ∂gaussianReal 0 1 = gaussianConst*density a := by
  rw [← integral_indicator measurableSet_Ioi,integral_gaussianReal_std]
  have he : (fun x : ℝ => (Ioi a).indicator (fun x=>x) x*density x) =
      (Ioi a).indicator (fun x => x*density x) := by
    funext x
    by_cases hx : x∈Ioi a <;> simp [hx]
  rw [he,integral_indicator measurableSet_Ioi,tail_first_moment]

lemma integral_cap (n : ℕ) (a : ℝ) :
    ∫ x : CE (n+1), (coneCap n a).indicator (fun _ => (1:ℝ)) x ∂stdGaussian (CE (n+1)) = capP n a := by
  rw [integral_split]
  have hi : Integrable (fun y => (coneCap n a).indicator (fun _ => (1:ℝ)) (join n y))
      ((gaussianReal 0 1).prod (stdGaussian (CE n))) :=
    ((measurePreserving_split n).symm.integrable_comp
      (((integrable_const (1:ℝ)).indicator (measurableSet_coneCap n a)).aestronglyMeasurable)).mpr
      ((integrable_const (1:ℝ)).indicator (measurableSet_coneCap n a))
  rw [integral_prod_symm _ hi]
  unfold capP
  apply integral_congr_ae
  filter_upwards [] with y
  rw [p_eq_integral_indicator]
  rfl

lemma moment_cap (n : ℕ) (a : ℝ) :
    ∫ x : CE (n+1), (coneCap n a).indicator (fun x => x 0) x ∂stdGaussian (CE (n+1)) = capM n a := by
  rw [integral_split]
  have hi : Integrable (fun y => (coneCap n a).indicator (fun x => x 0) (join n y))
      ((gaussianReal 0 1).prod (stdGaussian (CE n))) :=
    ((measurePreserving_split n).symm.integrable_comp
      ((integrable_coord.indicator (measurableSet_coneCap n a)).aestronglyMeasurable)).mpr
      (integrable_coord.indicator (measurableSet_coneCap n a))
  rw [integral_prod_symm _ hi]
  unfold capM
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← tail_first_gaussian,← integral_indicator measurableSet_Ioi]
  rfl

lemma integral_cone_norm {d : ℕ} (hd : 0<d) (K : Set (CE d))
    (hK : MeasurableSet K) (hcone : ∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K) :
    (∫ x : CE d, K.indicator (fun x => ‖x‖) x ∂stdGaussian (CE d)) =
      radial d (1/2)/radial (d-1) (1/2) * (stdGaussian (CE d)).real K := by
  let : NeZero d := ⟨by omega⟩
  have h0 := integral_homogeneous (ι:=Fin d) (K.indicator (fun _ => (1:ℝ))) 0 (by
    intro r hr x
    by_cases hx : x∈K <;> simp [hcone r hr x,hx])
  have h1 := integral_homogeneous (ι:=Fin d) (K.indicator (fun x => ‖x‖)) 1 (by
    intro r hr x
    by_cases hx : x∈K <;> simp [hcone r hr x,hx,norm_smul,Real.norm_eq_abs,abs_of_pos hr])
  have he : (fun θ : Metric.sphere (0:CE d) 1 => K.indicator (fun x => ‖x‖) θ.1) =
      fun θ : Metric.sphere (0:CE d) 1 => K.indicator (fun _ => (1:ℝ)) θ.1 := by
    funext θ
    by_cases hh : θ.1∈K <;> simp [hh, mem_sphere_zero_iff_norm.mp θ.2]
  rw [he] at h1
  simp only [Fintype.card_fin,Nat.add_zero,show d-1+1=d by omega] at h0 h1
  rw [integral_indicator hK,setIntegral_const,smul_eq_mul,mul_one] at h0
  have hr (q:ℕ) : (∫ r in Ioi (0:ℝ), r^q*Real.exp (-r^2/2))=radial q (1/2) := by
    unfold radial
    congr 1
    funext r; congr 2; ring
  rw [hr] at h0 h1
  rw [h1,h0]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (radial_pos (d-1) (b:=1/2) (by norm_num)).ne').mpr
  ring

lemma coneCap_criterion {a : ℝ} (ha : 0≤a) (x : CE (n+1)) :
    x∈coneCap n a ↔ a/Real.sqrt (1+a^2)*‖x‖ < x 0 := by
  have hp : 0 < Real.sqrt (1+a^2) := by positivity
  have hs := Real.sq_sqrt (show 0≤1+a^2 by positivity)
  have hn := norm_join_sq n (split n x)
  rw [join_split] at hn
  change ‖x‖^2 = (x 0)^2+‖(split n x).2‖^2 at hn
  change a*‖(split n x).2‖ < x 0 ↔ _
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  constructor
  · intro h
    have hx : 0 < x 0 := lt_of_le_of_lt (by positivity) h
    have hs1 : (a*‖(split n x).2‖)^2 < (x 0)^2 := sq_lt_sq₀ (by positivity) hx.le |>.mpr h
    have hs2 : (a*‖x‖)^2 < (x 0*Real.sqrt (1+a^2))^2 := by nlinarith only [hs1,hn,hs]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hs2
  · intro h
    have hx : 0 < x 0 := (mul_pos_iff_of_pos_right hp).mp (lt_of_le_of_lt (by positivity) h)
    have hs1 : (a*‖x‖)^2 < (x 0*Real.sqrt (1+a^2))^2 := (sq_lt_sq₀ (by positivity) (by positivity)).mpr h
    have hs2 : (a*‖(split n x).2‖)^2 < (x 0)^2 := by nlinarith only [hs1,hn,hs]
    exact (sq_lt_sq₀ (by positivity) hx.le).mp hs2

lemma moment_rearrange (K : Set (CE (n+1))) (hK : MeasurableSet K)
    (hcone : ∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K) {a : ℝ} (ha : 0≤a) :
    (∫ x : CE (n+1), K.indicator (fun x=>x 0) x ∂stdGaussian (CE (n+1))) ≤
      capM n a + a/Real.sqrt (1+a^2) * (radial (n+1) (1/2)/radial n (1/2)) *
        ((stdGaussian (CE (n+1))).real K-capP n a) := by
  let b := a/Real.sqrt (1+a^2)
  let C := coneCap n a
  have hn : Integrable (fun x : CE (n+1)=>‖x‖) (stdGaussian (CE (n+1))) := IsGaussian.integrable_id.norm
  have hf : Integrable (fun x : CE (n+1)=> x 0-b*‖x‖) (stdGaussian (CE (n+1))) :=
    integrable_coord.sub (hn.const_mul b)
  have hi := integral_mono (hf.indicator hK) (hf.indicator (measurableSet_coneCap n a)) (fun x => show
      K.indicator (fun x=>x 0-b*‖x‖) x ≤ C.indicator (fun x=>x 0-b*‖x‖) x from by
    by_cases hk : x∈K <;> by_cases hc : x∈C
    · simp [hk,hc]
    · simp only [indicator_of_mem hk,indicator_of_notMem hc]
      exact sub_nonpos.mpr (not_lt.mp (mt (coneCap_criterion ha x).mpr hc))
    · simp only [indicator_of_notMem hk,indicator_of_mem hc]
      exact sub_nonneg.mpr ((coneCap_criterion ha x).mp hc).le
    · simp [hk,hc])
  simp_rw [indicator_sub,indicator_const_mul] at hi
  rw [integral_sub (integrable_coord.indicator hK) ((hn.indicator hK).const_mul b),
    integral_const_mul,
    integral_sub (integrable_coord.indicator (measurableSet_coneCap n a))
      ((hn.indicator (measurableSet_coneCap n a)).const_mul b),integral_const_mul,
    integral_cone_norm (by omega) K hK hcone,
    integral_cone_norm (by omega) C (measurableSet_coneCap n a) (fun r hr x=>coneCap_smul a hr x),
    moment_cap,show n+1-1=n by omega] at hi
  have hp : (stdGaussian (CE (n+1))).real C = capP n a := by
    rw [← integral_cap,integral_indicator (measurableSet_coneCap n a),setIntegral_const]
    simp only [smul_eq_mul,mul_one]
    rfl
  rw [hp] at hi
  dsimp [b] at hi
  linarith only [hi]

end GaussianPropeller.Cap

namespace GaussianPropeller.Cap
open OneCell ProbabilityBounds Polar

lemma cap_parameter {b : ℝ} (hb : 0≤b) (hb1 : b<1) :
    Real.sqrt (1+(b/Real.sqrt (1-b^2))^2) = (Real.sqrt (1-b^2))⁻¹ ∧
    (b/Real.sqrt (1-b^2))/Real.sqrt (1+(b/Real.sqrt (1-b^2))^2)=b := by
  have hpos : 0<1-b^2 := by nlinarith only [hb,hb1]
  have hp : 0<Real.sqrt (1-b^2) := Real.sqrt_pos.mpr hpos
  have hs := Real.sq_sqrt hpos.le
  have he : 1+(b/Real.sqrt (1-b^2))^2 = ((Real.sqrt (1-b^2))⁻¹)^2 := by
    field_simp
    nlinarith only [hs]
  refine ⟨?_,?_⟩
  · rw [he,Real.sqrt_sq (by positivity)]
  · rw [he,Real.sqrt_sq (by positivity)]
    field_simp

lemma cone_three (K : Set (CE 3)) (hK : MeasurableSet K)
    (hcone : ∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K)
    (hP : (stdGaussian (CE 3)).real K ∈ Ioo (0:ℝ) 1)
    (hPh : (stdGaussian (CE 3)).real K ≤ 1/2) :
    (∫ x : CE 3, K.indicator (fun x=>x 0) x ∂stdGaussian (CE 3)) ≤
      4*gaussianConst*(stdGaussian (CE 3)).real K*(1-(stdGaussian (CE 3)).real K) := by
  let P := (stdGaussian (CE 3)).real K
  let b := 1-2*P
  have hb : 0≤b := by dsimp [b,P]; linarith only [hPh]
  have hb1 : b<1 := by dsimp [b,P]; linarith only [hP.1]
  have hh := cap_parameter hb hb1
  have hr := moment_rearrange (n:=2) K hK hcone (a:=b/Real.sqrt (1-b^2)) (by positivity)
  rw [capP_two,hh.2,capM_eq (by omega),hh.1,inv_inv] at hr
  have hs : 0≤1-b^2 := by nlinarith only [hb,hb1]
  rw [Real.sq_sqrt hs] at hr
  have he : (1-b)/2=P := by dsimp [b]; ring
  rw [he,show (stdGaussian (CE (2+1))).real K=P from rfl,sub_self,mul_zero,add_zero] at hr
  dsimp [b,P] at hr
  nlinarith only [hr]

end GaussianPropeller.Cap

namespace GaussianPropeller.Cap
open OneCell ProbabilityBounds Polar
open scoped Topology

lemma capP_deriv_three (a : ℝ) : HasDerivAt (capP 3)
    (-(2/Real.pi:ℝ)*(Real.sqrt (1+a^2))⁻¹^4) a := by
  have hh := integral_norm_pow_exp (ι:=Fin 3) 1 (a:=a^2/2) (by positivity)
  have hs := radial_scale 3 (b:=a^2/2+1/2) (by positivity)
  norm_num only [Fintype.card_fin, Nat.reduceSub, Nat.reduceAdd, pow_one] at hh
  have hd := hasDerivAt_capP (n:=3) a
  have he : (fun y : CE 3 => ‖y‖*density (a*‖y‖)) = fun y => ‖y‖*Real.exp (-(a^2/2)*‖y‖^2) := by
    funext y; unfold density; congr 2; ring
  rw [he,hh,hs,show 2*(a^2/2+1/2)=1+a^2 by ring,radial_half_three,radial_half_two] at hd
  convert hd using 1
  have hp : 0<Real.sqrt (2*Real.pi) := by positivity
  have hsq := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
  dsimp [gaussianConst]
  field_simp
  nlinarith only [hsq]

noncomputable def sphereTail (b:ℝ) := ∫ u in b..1, Real.sqrt (1-u^2)

lemma sphereTail_zero : sphereTail 0 = Real.pi/4 := by
  have hi : IntervalIntegrable (fun u:ℝ=>Real.sqrt (1-u^2)) volume (-1) 0 := by
    exact (by fun_prop : Continuous (fun u:ℝ=>Real.sqrt (1-u^2))).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u:ℝ=>Real.sqrt (1-u^2)) volume 0 1 := by
    exact (by fun_prop : Continuous (fun u:ℝ=>Real.sqrt (1-u^2))).intervalIntegrable _ _
  have he := intervalIntegral.integral_add_adjacent_intervals hi hj
  have hn := intervalIntegral.integral_comp_neg (f:=fun u:ℝ=>Real.sqrt (1-u^2)) (a:=(0:ℝ)) (b:=1)
  simp only [neg_zero,neg_sq] at hn
  rw [integral_sqrt_one_sub_sq] at he
  dsimp [sphereTail]
  linarith only [he,hn]

lemma hasDerivAt_sphereTail (b:ℝ) : HasDerivAt sphereTail (-Real.sqrt (1-b^2)) b := by
  apply intervalIntegral.integral_hasDerivAt_left
  · exact (by fun_prop : Continuous (fun u:ℝ=>Real.sqrt (1-u^2))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun u:ℝ=>Real.sqrt (1-u^2))).stronglyMeasurable.stronglyMeasurableAtFilter
  · fun_prop

lemma cap_parameter' {b:ℝ} (hb:b^2<1) :
    Real.sqrt (1+(b/Real.sqrt (1-b^2))^2) = (Real.sqrt (1-b^2))⁻¹ := by
  have hp : 0<Real.sqrt (1-b^2) := Real.sqrt_pos.mpr (by linarith only [hb])
  have hs := Real.sq_sqrt (show 0≤1-b^2 by linarith only [hb])
  have he : 1+(b/Real.sqrt (1-b^2))^2 = ((Real.sqrt (1-b^2))⁻¹)^2 := by
    field_simp; nlinarith only [hs]
  rw [he,Real.sqrt_sq (by positivity)]

lemma capP_three_sphere {b:ℝ} (hb:b∈Ioo (-1:ℝ) 1) :
    capP 3 (b/Real.sqrt (1-b^2)) = 2/Real.pi*sphereTail b := by
  have hd (x:ℝ) (hx:x∈Ioo (-1:ℝ) 1) :
      HasDerivAt (fun x=>capP 3 (x/Real.sqrt (1-x^2)))
        (-(2/Real.pi)*Real.sqrt (1-x^2)) x := by
    have hxs : x^2<1 := by nlinarith only [hx.1,hx.2]
    have hp : 0<Real.sqrt (1-x^2) := Real.sqrt_pos.mpr (by linarith only [hxs])
    have hs' := Real.sq_sqrt (show 0≤1-x^2 by linarith only [hxs])
    have hh := (capP_deriv_three (x/Real.sqrt (1-x^2))).comp x
      ((hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).const_sub 1 |>.sqrt (by change 1-x^2≠0; linarith only [hxs])) hp.ne')
    rw [cap_parameter' hxs,inv_inv] at hh
    convert hh using 1 <;> first | rfl | (dsimp; field_simp; ring_nf; try simp only [hs']; ring)
  have he := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-1:ℝ) 1).isPreconnected
    (fun x hx=>(hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>((hasDerivAt_sphereTail x).const_mul (2/Real.pi)).differentiableAt.differentiableWithinAt)
    (fun x hx=>by rw [(hd x hx).deriv,((hasDerivAt_sphereTail x).const_mul (2/Real.pi)).deriv]; ring)
    (x:=0) (by norm_num) (by rw [zero_div,capP_zero,sphereTail_zero]; field_simp; ring)
  exact he hb

end GaussianPropeller.Cap

end OAI
end CapBoundsSec

-- ===== CapNumeric =====
section CapNumericSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.CapNumeric
open Real Set
noncomputable def Q (t:ℝ) := (4/15:ℝ)-t/35-t^2/504
noncomputable def U (t:ℝ) := (1-t)*t^2*Real.sqrt (2*t)*Q t
noncomputable def R (t:ℝ) := (4/3:ℝ)-31*t/15+67*t^2/280+11*t^3/504

lemma hasDerivAt_Q (t:ℝ) : HasDerivAt Q (-1/35-2*t/504) t := by
  unfold Q
  convert (((hasDerivAt_id t).div_const 35).const_sub (4/15) |>.sub
    (((hasDerivAt_id t).pow 2).div_const 504)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
lemma hasDerivAt_R (t:ℝ) : HasDerivAt R (-31/15+67*t/140+11*t^2/168) t := by
  unfold R
  convert ((((hasDerivAt_id t).const_mul 31).div_const 15).const_sub (4/3) |>.add
    ((((hasDerivAt_id t).pow 2).const_mul 67).div_const 280) |>.add
    ((((hasDerivAt_id t).pow 3).const_mul 11).div_const 504)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
lemma hasDerivAt_U {t:ℝ} (ht:0<t) : HasDerivAt U (Real.sqrt (2*t)*t/2*R t) t := by
  have hs : 0<Real.sqrt (2*t) := by positivity
  have hsq := Real.sq_sqrt (show 0≤2*t by positivity)
  unfold U
  convert ((((hasDerivAt_id t).const_sub 1).mul ((hasDerivAt_id t).pow 2)).mul
    (((hasDerivAt_id t).const_mul 2).sqrt (by positivity)) |>.mul (hasDerivAt_Q t)) using 1 <;> first | rfl | (dsimp [Q,R]; field_simp; rw [hsq]; ring)

lemma Q_nonneg {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : 0≤Q t := by
  have hsq : t^2≤1 := by nlinarith only [ht.1,ht.2]
  unfold Q; linarith only [ht.2,hsq]
lemma Q_antitone : AntitoneOn Q (Icc (0:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold Q; fun_prop)
    (fun t ht=>(hasDerivAt_Q t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hasDerivAt_Q t).deriv]
  rw [interior_Icc] at ht
  linarith only [ht.1]
lemma R_antitone : AntitoneOn R (Icc (0:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold R; fun_prop)
    (fun t ht=>(hasDerivAt_R t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hasDerivAt_R t).deriv]
  rw [interior_Icc] at ht
  have hsq : t^2≤1 := by nlinarith only [ht.1,ht.2]
  linarith only [ht.2,hsq]

lemma U_middle {t:ℝ} (ht:t∈Icc (7067/10000:ℝ) (7068/10000:ℝ)) : U t < (428/10000:ℝ) := by
  have ht0 : 0≤t := by linarith only [ht.1]
  have ht1 : t≤1 := by linarith only [ht.2]
  have hq : Q t≤Q (7067/10000) := Q_antitone (by norm_num) ⟨ht0,ht1⟩ ht.1
  have hs : Real.sqrt (2*t)≤1189/1000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [ht.2]⟩
  have ht2 : t^2≤(7068/10000:ℝ)^2 := (sq_le_sq₀ ht0 (by norm_num)).mpr ht.2
  have hp := mul_le_mul (show 1-t≤2933/10000 by linarith only [ht.1]) ht2 (sq_nonneg t) (by norm_num)
  have hp' := mul_le_mul hp hs (Real.sqrt_nonneg _) (by norm_num)
  have hp'' := mul_le_mul hp' hq (Q_nonneg ⟨ht0,ht1⟩) (by norm_num)
  dsimp [U]
  exact hp''.trans_lt (by norm_num [Q])

lemma U_bound {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : U t < (428/10000:ℝ) := by
  have hl : MonotoneOn U (Icc (0:ℝ) (7067/10000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold U Q; fun_prop)
      (fun x hx=>(hasDerivAt_U (by rw [interior_Icc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_U hx.1).deriv]
    have hR := R_antitone ⟨hx.1.le,by linarith only [hx.2]⟩ (by norm_num) hx.2.le
    have hpos : 0≤R (7067/10000) := by norm_num [R]
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx.1.le) (by norm_num)) (hpos.trans hR)
  have hu : AntitoneOn U (Icc (7068/10000:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold U Q; fun_prop)
      (fun x hx=>(hasDerivAt_U (by rw [interior_Icc] at hx; linarith only [hx.1])).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0<x := by linarith only [hx.1]
    rw [(hasDerivAt_U hx0).deriv]
    have hR := R_antitone (by norm_num) ⟨hx0.le,hx.2.le⟩ hx.1.le
    have hneg : R (7068/10000)≤0 := by norm_num [R]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hR.trans hneg)
  by_cases htl : t≤7067/10000
  · exact (hl ⟨ht.1,htl⟩ (by norm_num) htl).trans_lt (U_middle (by norm_num))
  by_cases htu : 7068/10000≤t
  · exact (hu (by norm_num) ⟨htu,ht.2⟩ htu).trans_lt (U_middle (by norm_num))
  exact U_middle ⟨(lt_of_not_ge htl).le,(lt_of_not_ge htu).le⟩

end GaussianPropeller.CapNumeric

namespace GaussianPropeller.Cap
open OneCell ProbabilityBounds Polar CapNumeric

lemma integral_u_sqrt {b:ℝ} (hb:b∈Icc (0:ℝ) 1) :
    (∫ u in b..1, u*Real.sqrt (1-u^2)) = (1-b^2)*Real.sqrt (1-b^2)/3 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.2
    (f:=fun u:ℝ=>-(1-u^2)*Real.sqrt (1-u^2)/3)
    (f':=fun u:ℝ=>u*Real.sqrt (1-u^2)) (by fun_prop) (fun u hu=>?_)
    (by exact (by fun_prop : Continuous (fun u:ℝ=>u*Real.sqrt (1-u^2))).intervalIntegrable _ _)
  · simp only [one_pow,sub_self,neg_zero,zero_mul,zero_div,zero_sub] at hh
    rw [hh]; ring
  have hu0 : 0≤u := hb.1.trans hu.1.le
  have hsq : u^2<1 := by nlinarith only [hu0,hu.2]
  have hp : 0<Real.sqrt (1-u^2) := by positivity
  have hs := Real.sq_sqrt (show 0≤1-u^2 by linarith only [hsq])
  have hd := ((hasDerivAt_id u).pow 2).const_sub 1
  convert ((hd.neg.mul (hd.sqrt (by change 1-u^2≠0; linarith only [hsq]))).div_const 3) using 1 <;> first | rfl | (dsimp; field_simp; rw [hs]; ring)

noncomputable def sphereGap (b:ℝ) := ∫ u in b..1, (u-b)*Real.sqrt (1-u^2)

lemma sphereGap_eq {b:ℝ} (hb:b∈Icc (0:ℝ) 1) :
    sphereGap b = (1-b^2)*Real.sqrt (1-b^2)/3-b*sphereTail b := by
  have he : (fun u:ℝ => (u-b)*Real.sqrt (1-u^2)) =
      fun u=> u*Real.sqrt (1-u^2)-b*Real.sqrt (1-u^2) := by funext u; ring
  rw [sphereGap,he,intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun u:ℝ=>u*Real.sqrt (1-u^2))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u:ℝ=>b*Real.sqrt (1-u^2))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_u_sqrt hb]
  rfl

lemma sqrt_two_upper {s:ℝ} (hs:s∈Icc (0:ℝ) 1) :
    Real.sqrt (2*s-s^2) ≤ Real.sqrt (2*s)*(1-s/4-s^2/32) := by
  have hs2 : s^2≤1 := by nlinarith only [hs.1,hs.2]
  have hp : 0≤1-s/4-s^2/32 := by linarith only [hs.2,hs2]
  have ha : 0≤2*s-s^2 := by nlinarith only [hs.1,hs.2]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hp)).mp
  rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) hs.1)]
  have he : 2*s*(1-s/4-s^2/32)^2-(2*s-s^2) = s^4/32+s^5/512 := by ring
  nlinarith only [he,pow_nonneg hs.1 4,pow_nonneg hs.1 5]

lemma hasDerivAt_sqrt_two {s:ℝ} (hs:0<s) : HasDerivAt (fun s:ℝ=>Real.sqrt (2*s))
    (Real.sqrt (2*s)/(2*s)) s := by
  have hp : 0<Real.sqrt (2*s) := by positivity
  have hsq := Real.sq_sqrt (show 0≤2*s by positivity)
  convert (((hasDerivAt_id s).const_mul 2).sqrt (by positivity)) using 1 <;> first | rfl | (dsimp; field_simp; nlinarith only [hsq])

noncomputable def gapPrim (t s:ℝ) := Real.sqrt (2*s)*
    (2*t*s/3-(2/5+t/10)*s^2+(1/14-t/112)*s^3+s^4/144)

lemma hasDerivAt_gapPrim (t:ℝ) {s:ℝ} (hs:0<s) : HasDerivAt (gapPrim t)
    ((t-s)*Real.sqrt (2*s)*(1-s/4-s^2/32)) s := by
  unfold gapPrim
  convert (hasDerivAt_sqrt_two hs).mul
    (((((hasDerivAt_id s).const_mul (2*t)).div_const 3).sub
      (((hasDerivAt_id s).pow 2).const_mul (2/5+t/10))).add
      (((hasDerivAt_id s).pow 3).const_mul (1/14-t/112)) |>.add
      (((hasDerivAt_id s).pow 4).div_const 144)) using 1 <;> first | rfl | (dsimp; field_simp; ring)

lemma sphereGap_upper {b:ℝ} (hb:b∈Icc (0:ℝ) 1) :
    b*sphereGap b ≤ U (1-b) := by
  let t := 1-b
  have ht : t∈Icc (0:ℝ) 1 := ⟨by dsimp [t]; linarith only [hb.2],by dsimp [t]; linarith only [hb.1]⟩
  have hsub := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=t)
    (fun u:ℝ=>(u-b)*Real.sqrt (1-u^2)) 1
  have he : (fun s:ℝ=>(1-s-b)*Real.sqrt (1-(1-s)^2)) =
      fun s=>(t-s)*Real.sqrt (2*s-s^2) := by funext s; dsimp [t]; rw [show 1-(1-s)^2=2*s-s^2 by ring]; ring
  rw [he,show 1-t=b by dsimp [t]; ring,sub_zero] at hsub
  have hi := intervalIntegral.integral_mono_on (μ:=volume) ht.1
    ((by fun_prop : Continuous (fun s:ℝ=>(t-s)*Real.sqrt (2*s-s^2))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s:ℝ=>(t-s)*Real.sqrt (2*s)*(1-s/4-s^2/32))).intervalIntegrable _ _)
    (fun s hs=>show (t-s)*Real.sqrt (2*s-s^2)≤(t-s)*Real.sqrt (2*s)*(1-s/4-s^2/32) from by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sqrt_two_upper ⟨hs.1,hs.2.trans ht.2⟩) (sub_nonneg.mpr hs.2))
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (f:=gapPrim t) (by unfold gapPrim; fun_prop)
    (fun s hs=>hasDerivAt_gapPrim t hs.1)
    ((by fun_prop : Continuous (fun s:ℝ=>(t-s)*Real.sqrt (2*s)*(1-s/4-s^2/32))).intervalIntegrable _ _)
  rw [hsub,hj,show gapPrim t 0=0 by simp [gapPrim],sub_zero] at hi
  have hh := mul_le_mul_of_nonneg_left hi hb.1
  change b*sphereGap b≤_ at hh
  convert hh using 1
  dsimp [gapPrim,U,CapNumeric.Q,t]
  ring

end GaussianPropeller.Cap

namespace GaussianPropeller.Cap
open OneCell ProbabilityBounds Polar CapNumeric

lemma cone_four (K : Set (CE 4)) (hK : MeasurableSet K)
    (hcone : ∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K)
    (hP : 0<(stdGaussian (CE 4)).real K)
    (hM0 : 0≤∫ x : CE 4, K.indicator (fun x=>x 0) x ∂stdGaussian (CE 4)) :
    (∫ x : CE 4, K.indicator (fun x=>x 0) x ∂stdGaussian (CE 4))^2 ≤
      (963/2500:ℝ)*(stdGaussian (CE 4)).real K := by
  let P := (stdGaussian (CE 4)).real K
  let M := ∫ x : CE 4, K.indicator (fun x=>x 0) x ∂stdGaussian (CE 4)
  let ρ := 3*Real.sqrt (2*Real.pi)/4
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρsq : ρ^2=9*Real.pi/8 := by
    dsimp [ρ]
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hρrad : radial 4 (1/2)/radial 3 (1/2)=ρ := by
    rw [radial_half_four,radial_half_three]; dsimp [ρ]; ring
  have hφ : gaussianConst=ρ*(2/Real.pi)/3 := by
    have hs := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
    dsimp [gaussianConst,ρ]
    field_simp
    nlinarith only [hs]
  have hm : M≤ρ*P := by
    have hn : Integrable (fun x:CE 4=>‖x‖) (stdGaussian (CE 4)) := IsGaussian.integrable_id.norm
    have hh := integral_mono (integrable_coord.indicator hK) (hn.indicator hK) (fun x=>show
        K.indicator (fun x=>x 0) x≤K.indicator (fun x=>‖x‖) x from by
      by_cases hx:x∈K
      · simp only [indicator_of_mem hx]
        exact (le_abs_self _).trans (PiLp.norm_apply_le x 0)
      · simp [hx])
    rw [integral_cone_norm (by omega) K hK hcone,hρrad] at hh
    exact hh
  let b := M/(2*ρ*P)
  have hb : 0≤b := div_nonneg hM0 (by positivity)
  have hbhalf : b≤1/2 := (div_le_iff₀ (by positivity : 0<2*ρ*P)).mpr (by nlinarith only [hm])
  have hb1 : b<1 := by linarith only [hbhalf]
  have hM : M=2*ρ*P*b := by dsimp [b]; field_simp [ne_of_gt (show 0<P from hP)]
  have hh := cap_parameter hb hb1
  have hr := moment_rearrange (n:=3) K hK hcone (a:=b/Real.sqrt (1-b^2)) (by positivity)
  rw [capM_eq (by omega),hh.2,hh.1,inv_inv,capP_three_sphere ⟨by linarith only [hb],hb1⟩,
    hρrad] at hr
  have hs := Real.sq_sqrt (show 0≤1-b^2 by nlinarith only [hb,hb1])
  have hg := sphereGap_eq ⟨hb,hb1.le⟩
  have he : gaussianConst*Real.sqrt (1-b^2)^3+b*ρ*(P-(2/Real.pi)*sphereTail b) =
      ρ*(b*P+(2/Real.pi)*sphereGap b) := by
    rw [hφ,hg]
    have hs3 : Real.sqrt (1-b^2)^3 = (1-b^2)*Real.sqrt (1-b^2) := by
      rw [pow_succ,hs]
    rw [hs3]; ring
  change M≤gaussianConst*Real.sqrt (1-b^2)^3+b*ρ*(P-(2/Real.pi)*sphereTail b) at hr
  rw [he] at hr
  have hu : b*sphereGap b≤428/10000 :=
    (sphereGap_upper ⟨hb,hb1.le⟩).trans (U_bound ⟨by linarith only [hb1],by linarith only [hb]⟩).le
  have hmb : M*b/2≤ρ*(2/Real.pi)*(b*sphereGap b) := by
    have hh := mul_le_mul_of_nonneg_right hr hb
    have he : ρ*(b*P+(2/Real.pi)*sphereGap b)*b = M*b/2+ρ*(2/Real.pi)*(b*sphereGap b) := by rw [hM]; ring
    rw [he] at hh
    linarith only [hh]
  calc
    M^2 = (4*ρ*P)*(M*b/2) := by rw [hM]; ring
    _ ≤ (4*ρ*P)*(ρ*(2/Real.pi)*(b*sphereGap b)) := mul_le_mul_of_nonneg_left hmb (by positivity)
    _ ≤ (4*ρ*P)*(ρ*(2/Real.pi)*(428/10000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ = (963/2500)*P := by
      calc
        _ = (428/10000)*8*ρ^2/Real.pi*P := by ring
        _ = _ := by rw [hρsq]; field_simp; ring

end GaussianPropeller.Cap

end OAI
end CapNumericSec

-- ===== CapReduction =====
section CapReductionSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.Reduction
open Coords
variable {d k n : ℕ} [NeZero k]

omit [NeZero k] in
lemma closedCell_cone [NeZero k] (z : Fin k → Space d) (i : Fin k) (r:ℝ) (hr:0<r)
    (x:Space d) : r•x ∈ closedCell z i ↔ x∈closedCell z i := by
  simp only [closedCell, mem_ofPred_eq,inner_smul_right]
  exact forall_congr' (fun j => mul_le_mul_iff_right₀ hr)

lemma coordinates_law {V : Submodule ℝ (Space d)}
    (b : OrthonormalBasis (Fin (n+1)) ℝ V) :
    (gaussian d).map (fun x => b.repr (V.orthogonalProjectionOnto x)) = gaussian (n+1) := by
  have ho : Orthonormal ℝ (fun j => (b j : Space d)) := by
    constructor
    · intro j; exact b.orthonormal.1 j
    · intro j l hjl; exact b.orthonormal.2 hjl
  have he : (fun x => b.repr (V.orthogonalProjectionOnto x)) =
      WithLp.toLp 2 ∘ (fun x => fun j => ⟪(b j:Space d),x⟫) := by
    funext x; ext j
    simp only [Function.comp_apply,WithLp.ofLp_toLp,OrthonormalBasis.repr_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  unfold gaussian
  rw [he,← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop),
    Analytic.map_orthonormal_stdGaussian _ ho,map_pi_eq_stdGaussian]

lemma exists_span_cone {z : Fin k → Space d} (hsum : ∑ j,z j=0)
    (hneg : Pairwise (fun j l=>⟪z j,z l⟫<0)) (i:Fin k) (hzi:z i≠0)
    (hdim : k-1=n+1) (hcen : centroid (closedCell z i)=z i) :
    ∃ K : Set (Space (n+1)), MeasurableSet K ∧
      (∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K) ∧
      (gaussian (n+1)).real K=(gaussian d).real (closedCell z i) ∧
      (∫ x, K.indicator (fun x : Space (n+1)=> x 0) x ∂gaussian (n+1))=‖z i‖ := by
  let V := Submodule.span ℝ (range z)
  let zv : Fin k → V := fun j=>⟨z j,Submodule.subset_span (mem_range_self j)⟩
  have hnorm : 0<‖z i‖ := norm_pos_iff.mpr hzi
  let e : V := ‖z i‖⁻¹ • zv i
  have he : ‖e‖=1 := by simp [e,zv,norm_smul,hnorm.ne']
  obtain ⟨b,hb⟩ := exists_basis_zero
    (show Module.finrank ℝ V=n+1 by rw [Gram.finrank_span z hneg hsum i,Fintype.card_fin,hdim]) e he
  let T : Space d → Space (n+1) := fun x=> b.repr (V.orthogonalProjectionOnto x)
  let w : Fin k → Space (n+1) := fun j=>b.repr (zv j)
  let K := closedCell w i
  have hT : Continuous T := b.repr.continuous.comp V.orthogonalProjectionOnto.continuous
  have hm : (gaussian d).map T=gaussian (n+1) := coordinates_law b
  have hs : ∀ j x, ⟪w j,T x⟫=⟪z j,x⟫ := by
    intro j x
    dsimp [w,T]
    rw [b.repr.inner_map_map,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hp : T ⁻¹' K=closedCell z i := by
    ext x
    simp only [K,closedCell,mem_preimage,mem_ofPred_eq,hs]
  refine ⟨K,measurableSet_closedCell w i,closedCell_cone w i,?_,?_⟩
  · rw [← hm,measureReal_def,Measure.map_apply hT.measurable (measurableSet_closedCell w i),hp]
    rfl
  have ht0 : ∀ x, T x 0=‖z i‖⁻¹*⟪z i,x⟫ := by
    intro x
    dsimp [T]
    rw [b.repr_apply_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,hb]
    simp only [e,Submodule.coe_smul,zv,real_inner_smul_left]
  have hi := integral_map (μ:=gaussian d) (φ:=T)
    (f:=K.indicator (fun x:Space (n+1)=>x 0)) hT.aemeasurable
    (((by fun_prop : Continuous (fun x:Space (n+1)=>x 0)).stronglyMeasurable.indicator
      (measurableSet_closedCell w i)).aestronglyMeasurable)
  rw [hm] at hi
  rw [hi]
  have heq : (fun x => K.indicator (fun x:Space (n+1)=>x 0) (T x)) =
      (closedCell z i).indicator (fun x=>‖z i‖⁻¹*⟪z i,x⟫) := by
    funext x
    have hh : T x∈K ↔ x∈closedCell z i := Set.ext_iff.mp hp x
    by_cases hx : x∈closedCell z i
    · simp only [indicator_of_mem hx,indicator_of_mem (hh.mpr hx),ht0]
    · simp only [indicator_of_notMem hx,indicator_of_notMem (mt hh.mp hx)]
  rw [heq,integral_indicator (measurableSet_closedCell z i),integral_const_mul]
  have hinner : (∫ x in closedCell z i, ⟪z i,x⟫ ∂gaussian d) =
      ⟪z i,centroid (closedCell z i)⟫ := Pair.integral_inner_eq_inner_integral _ _
  rw [hinner]
  change ‖z i‖⁻¹*⟪z i,centroid (closedCell z i)⟫=‖z i‖
  rw [hcen,real_inner_self_eq_norm_sq]
  field_simp

lemma minimal_span_cone {A:Fin k→Set (Space d)} (hA:MinimalOptimal A)
    (hpos:0<value A) (hactive:∀ j,gaussian d (A j)≠0) (i:Fin k) (hdim:k-1=n+1) :
    ∃ K : Set (Space (n+1)), MeasurableSet K ∧
      (∀ r:ℝ, 0<r → ∀ x, r•x∈K ↔ x∈K) ∧
      (gaussian (n+1)).real K=(gaussian d).real (A i) ∧
      (∫ x, K.indicator (fun x : Space (n+1)=> x 0) x ∂gaussian (n+1))=‖centroid (A i)‖ := by
  obtain ⟨K,hK,hcone,hP,hM⟩ := exists_span_cone (sum_centroid_eq_zero hA.1.1)
    (fun j l hjl => negative_inner_of_minimal hA hjl (hactive j) (hactive l))
    i (active_centroid_ne_zero hA hpos (hactive i)) hdim
    (centroid_closedCell hA hpos (hactive i))
  refine ⟨K,hK,hcone,hP.trans ?_,hM⟩
  rw [measureReal_def,measureReal_def,measure_congr (active_eq_closedCell_ae hA hpos (hactive i))]

end GaussianPropeller.Reduction

end OAI
end CapReductionSec

-- ===== Geometry =====
section GeometrySec

namespace OAI

universe uE uι

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.Geometry

open scoped RealInnerProductSpace

lemma pair_factor_le_eight {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 1) :
    (1 + c)^2 * ((1 + a)^2 + (1 + b)^2) ≤ 8 := by
  have hc1 : c ≤ 1 := by linarith
  have hab : a + b ≤ 1 - c := by linarith
  have hab2 := (sq_le_sq₀ (by linarith : 0 ≤ a+b) (by linarith : 0 ≤ 1-c)).mpr hab
  have hu : (1+a)^2 + (1+b)^2 ≤ (2-c)^2 + 1 := by
    nlinarith only [hab, hab2, mul_nonneg ha hb]
  have hmul := mul_le_mul_of_nonneg_left hu (sq_nonneg (1+c))
  have hc2 := (sq_le_sq₀ hc (by norm_num : (0:ℝ) ≤ 1)).mpr hc1
  have hpos : 0 ≤ (1-c)^2 * (3-c^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  have hid : 8 - (1+c)^2 * ((2-c)^2+1) = (1-c)^2*(3-c^2) := by ring
  linarith only [hmul, hpos, hid]

lemma triple_factor_le_ten {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 1) :
    (1+a)^2*(1+b)^2 + (1+a)^2*(1+c)^2 + (1+b)^2*(1+c)^2 ≤ 10 := by
  let s := a+b+c
  let p := a*b+a*c+b*c
  let q := a*b*c
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := hs
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hs2 : s^2 ≤ 1 := by nlinarith only [hs0, hs1, mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hps : 3*p ≤ s^2 := by
    dsimp [p,s]
    nlinarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  have hp1 : p ≤ 1/3 := by linarith only [hps,hs2]
  have hsp : s*p ≤ 1/3 := (mul_le_mul_of_nonneg_right hs1 hp0).trans (by simpa using hp1)
  have hp2 : p^2 ≤ 1/9 := by
    have hh := (sq_le_sq₀ hp0 (by norm_num : (0:ℝ) ≤ 1/3)).mpr hp1
    norm_num at hh ⊢
    exact hh
  have hq : 0 ≤ (6+2*s)*q := mul_nonneg (by positivity) hq0
  have hid : (1+a)^2*(1+b)^2 + (1+a)^2*(1+c)^2 + (1+b)^2*(1+c)^2 =
      3+4*s+2*s^2+2*s*p+p^2-(6+2*s)*q := by dsimp [s,p,q]; ring
  rw [hid]
  linarith only [hs1, hs2, hsp, hp2, hq]

lemma row_two_le {ι : Type uι} {E : Type uE} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → E)
    (hw : ∑ i, w i = 0) (hneg : ∀ i j, i ≠ j → ⟪w i, w j⟫ ≤ 0)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    -⟪w i, w j⟫ - ⟪w i, w k⟫ ≤ ‖w i‖^2 := by
  have hr : ∑ l ∈ Finset.univ.erase i, -⟪w i, w l⟫ = ‖w i‖^2 := by
    have hsum : ∑ l, ⟪w i, w l⟫ = 0 := by rw [← inner_sum, hw, inner_zero_right]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
    rw [Finset.sum_neg_distrib, real_inner_self_eq_norm_sq] at *
    linarith only [hsum]
  rw [← hr]
  have hsub : ({j,k} : Finset ι) ⊆ Finset.univ.erase i := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp [hij.symm]
    · simp [hik.symm]
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun l hl _ => neg_nonneg.mpr (hneg i l (Finset.mem_erase.mp hl).1.symm))
  simpa only [Finset.sum_pair hjk, sub_eq_add_neg] using h

lemma row_determinants_lower {h₁ h₂ h₃ u v : ℝ}
    (hu : u ≤ 0) (hv : v ≤ 0) (hr : -u-v ≤ h₃) :
    h₃*(h₁+h₂-h₃) ≤ (h₃*h₁-u^2)+(h₃*h₂-v^2) := by
  have hp : 0 ≤ -u-v := by linarith
  have hh : 0 ≤ h₃ := hp.trans hr
  have hs := (sq_le_sq₀ hp hh).mpr hr
  nlinarith only [hs, mul_nonneg (neg_nonneg.mpr hu) (neg_nonneg.mpr hv)]

lemma three_correlations_lower {h₁ h₂ h₃ s ρ₁₂ ρ₁₃ ρ₂₃ : ℝ}
    (hs : 0 ≤ s) (hh₁ : s ≤ h₁) (hh₂ : s ≤ h₂) (hh₃ : s ≤ h₃)
    (h₁₂ : -1 ≤ ρ₁₂ ∧ ρ₁₂ ≤ 0) (h₁₃ : -1 ≤ ρ₁₃ ∧ ρ₁₃ ≤ 0)
    (h₂₃ : -1 ≤ ρ₂₃ ∧ ρ₂₃ ≤ 0) (hvar : 0 ≤ 3+2*(ρ₁₂+ρ₁₃+ρ₂₃)) :
    (3/2:ℝ)*s^2 ≤ h₁*h₂*(1-ρ₁₂^2)+h₁*h₃*(1-ρ₁₃^2)+h₂*h₃*(1-ρ₂₃^2) := by
  have hb {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 0) : x^2 ≤ -x := by
    nlinarith only [mul_nonneg (by linarith only [hx.1] : 0 ≤ 1+x) (neg_nonneg.mpr hx.2)]
  have hv₁₂ : 0 ≤ 1-ρ₁₂^2 := by nlinarith only [hb h₁₂, h₁₂.1]
  have hv₁₃ : 0 ≤ 1-ρ₁₃^2 := by nlinarith only [hb h₁₃, h₁₃.1]
  have hv₂₃ : 0 ≤ 1-ρ₂₃^2 := by nlinarith only [hb h₂₃, h₂₃.1]
  have hsum : 3/2 ≤ (1-ρ₁₂^2)+(1-ρ₁₃^2)+(1-ρ₂₃^2) := by
    linarith only [hb h₁₂, hb h₁₃, hb h₂₃, hvar]
  have hprod {a b : ℝ} (ha : s ≤ a) (hb : s ≤ b) : s^2 ≤ a*b := by
    simpa only [pow_two] using mul_le_mul ha hb hs (hs.trans ha)
  calc
    (3/2:ℝ)*s^2 ≤ ((1-ρ₁₂^2)+(1-ρ₁₃^2)+(1-ρ₂₃^2))*s^2 :=
      mul_le_mul_of_nonneg_right hsum (sq_nonneg s)
    _ = s^2*(1-ρ₁₂^2)+s^2*(1-ρ₁₃^2)+s^2*(1-ρ₂₃^2) := by ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (hprod hh₁ hh₂) hv₁₂)
      (mul_le_mul_of_nonneg_right (hprod hh₁ hh₃) hv₁₃))
      (mul_le_mul_of_nonneg_right (hprod hh₂ hh₃) hv₂₃)

section InnerProduct
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def unitVector (w : E) : E := ‖w‖⁻¹ • w

lemma unitVector_norm {w : E} (hw : w ≠ 0) : ‖unitVector w‖ = 1 := by
  simp [unitVector, norm_smul, norm_ne_zero_iff.mpr hw]

lemma unitVector_inner_cancel (u v : E) :
    ‖u‖ * ‖v‖ * ⟪unitVector u, unitVector v⟫ = ⟪u,v⟫ := by
  by_cases hu : u = 0
  · simp [hu, unitVector]
  by_cases hv : v = 0
  · simp [hv, unitVector]
  simp only [unitVector, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

lemma unitVector_inner_nonpos {u v : E} (h : ⟪u,v⟫ ≤ 0) :
    ⟪unitVector u, unitVector v⟫ ≤ 0 := by
  simp only [unitVector, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) h)

lemma unitVector_inner_bounds {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ⟪u,v⟫ ≤ 0) :
    -1 ≤ ⟪unitVector u, unitVector v⟫ ∧ ⟪unitVector u, unitVector v⟫ ≤ 0 := by
  have hc := norm_inner_le_norm (𝕜 := ℝ) (unitVector u) (unitVector v)
  rw [unitVector_norm hu, unitVector_norm hv, mul_one, Real.norm_eq_abs] at hc
  exact ⟨(abs_le.mp hc).1, unitVector_inner_nonpos h⟩

lemma unitVector_variance (u v w : E) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    0 ≤ 3 + 2 * (⟪unitVector u, unitVector v⟫ + ⟪unitVector u, unitVector w⟫ +
      ⟪unitVector v, unitVector w⟫) := by
  have h := sq_nonneg ‖unitVector u + unitVector v + unitVector w‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
    unitVector_norm hu, unitVector_norm hv, unitVector_norm hw] at h
  nlinarith only [h]

lemma gram_det_unitVector (u v : E) :
    ‖u‖^2 * ‖v‖^2 * (1-⟪unitVector u, unitVector v⟫^2) =
      ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2 := by
  calc
    _ = ‖u‖^2*‖v‖^2-(‖u‖*‖v‖*⟪unitVector u, unitVector v⟫)^2 := by ring
    _ = _ := by rw [unitVector_inner_cancel]

lemma three_gram_determinants_lower (u v w : E) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : ⟪u,v⟫ ≤ 0) (huw : ⟪u,w⟫ ≤ 0) (hvw : ⟪v,w⟫ ≤ 0)
    {s : ℝ} (hs : 0 ≤ s) (hsu : s ≤ ‖u‖^2) (hsv : s ≤ ‖v‖^2) (hsw : s ≤ ‖w‖^2) :
    (3/2:ℝ)*s^2 ≤ (‖u‖^2*‖v‖^2-⟪u,v⟫^2) + (‖u‖^2*‖w‖^2-⟪u,w⟫^2) +
      (‖v‖^2*‖w‖^2-⟪v,w⟫^2) := by
  have h := three_correlations_lower hs hsu hsv hsw
    (unitVector_inner_bounds hu hv huv) (unitVector_inner_bounds hu hw huw)
    (unitVector_inner_bounds hv hw hvw) (unitVector_variance u v w hu hv hw)
  simpa only [gram_det_unitVector] using h

lemma gram_det_nonneg (u v : E) : 0 ≤ ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  have h := real_inner_mul_inner_self_le u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith only [h]

lemma first_constraint_of_pair_bounds (u v w : E) {t c L κ a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hsum : a+b+q ≤ 1)
    (hc : t^2 ≤ c) (hw : c-t^2 ≤ ‖w‖^2)
    (hdiag : L-c-2*t^2 ≤ ‖u‖^2+‖v‖^2-‖w‖^2)
    (hwu : ⟪w,u⟫ ≤ 0) (hwv : ⟪w,v⟫ ≤ 0)
    (hrow : -⟪w,u⟫-⟪w,v⟫ ≤ ‖w‖^2)
    (hpair₁ : ‖w‖^2*‖u‖^2-⟪w,u⟫^2 ≤ κ^2*t^2*(1+q)^2*(1+a)^2)
    (hpair₂ : ‖w‖^2*‖v‖^2-⟪w,v⟫^2 ≤ κ^2*t^2*(1+q)^2*(1+b)^2) :
    (c-t^2)*(L-c-2*t^2) ≤ 8*κ^2*t^2 := by
  have hlower : (c-t^2)*(L-c-2*t^2) ≤
      (‖w‖^2*‖u‖^2-⟪w,u⟫^2)+(‖w‖^2*‖v‖^2-⟪w,v⟫^2) := by
    by_cases hsign : 0 ≤ L-c-2*t^2
    · exact (mul_le_mul hw hdiag hsign (sq_nonneg ‖w‖)).trans
        (row_determinants_lower hwu hwv hrow)
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) (le_of_not_ge hsign)).trans
        (add_nonneg (gram_det_nonneg w u) (gram_det_nonneg w v))
  have hu := mul_le_mul_of_nonneg_left (pair_factor_le_eight ha hb hq hsum)
    (mul_nonneg (sq_nonneg κ) (sq_nonneg t))
  nlinarith only [hlower, hpair₁, hpair₂, hu]

lemma second_constraint_of_pair_bounds (u v w : E)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {t c κ a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hsum : a+b+q ≤ 1)
    (hc : t^2 ≤ c) (hsu : c-t^2 ≤ ‖u‖^2) (hsv : c-t^2 ≤ ‖v‖^2)
    (hsw : c-t^2 ≤ ‖w‖^2) (huv : ⟪u,v⟫ ≤ 0) (huw : ⟪u,w⟫ ≤ 0) (hvw : ⟪v,w⟫ ≤ 0)
    (hpair₁ : ‖u‖^2*‖v‖^2-⟪u,v⟫^2 ≤ κ^2*t^2*(1+a)^2*(1+b)^2)
    (hpair₂ : ‖u‖^2*‖w‖^2-⟪u,w⟫^2 ≤ κ^2*t^2*(1+a)^2*(1+q)^2)
    (hpair₃ : ‖v‖^2*‖w‖^2-⟪v,w⟫^2 ≤ κ^2*t^2*(1+b)^2*(1+q)^2) :
    (3/2:ℝ)*(c-t^2)^2 ≤ 10*κ^2*t^2 := by
  have hlow := three_gram_determinants_lower u v w hu hv hw huv huw hvw
    (sub_nonneg.mpr hc) hsu hsv hsw
  have hup := mul_le_mul_of_nonneg_left (triple_factor_le_ten ha hb hq hsum)
    (mul_nonneg (sq_nonneg κ) (sq_nonneg t))
  nlinarith only [hlow, hpair₁, hpair₂, hpair₃, hup]

end InnerProduct

end GaussianPropeller.Geometry

end OAI
end GeometrySec

-- ===== FourReduction =====
section FourReductionSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
open Metric
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianPropeller.Reduction
variable {d k : ℕ}

lemma residual_inner_base {z y:Space d} (hz:z≠0) :
    ⟪z,y⟫ = -residualCoefficient z y*‖z‖^2 := by
  unfold residualCoefficient
  field_simp

lemma residual_norm_sq {z y:Space d} (hz:z≠0) :
    ‖residualVector z y‖^2=‖y‖^2-(residualCoefficient z y)^2*‖z‖^2 := by
  rw [residualVector,norm_add_sq_real,real_inner_smul_right,norm_smul]
  rw [real_inner_comm z y,residual_inner_base hz]
  simp only [mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma residual_inner {z y v:Space d} (hz:z≠0) :
    ⟪residualVector z y,residualVector z v⟫ =
      ⟪y,v⟫-residualCoefficient z y*residualCoefficient z v*‖z‖^2 := by
  simp only [residualVector,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm z y,residual_inner_base hz (y:=y),residual_inner_base hz (y:=v)]
  ring

lemma residual_coefficient_sum (z:Fin k→Space d) (hsum:∑ j,z j=0) (i:Fin k) (hi:z i≠0) :
    ∑ j ∈ Finset.univ.erase i,residualCoefficient (z i) (z j)=1 := by
  have hh : ∑ j ∈ Finset.univ.erase i,⟪z i,z j⟫ = -‖z i‖^2 := by
    have he := congrArg (fun y=>⟪z i,y⟫) hsum
    rw [inner_sum,inner_zero_right,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq] at he
    linarith only [he]
  simp only [residualCoefficient,←Finset.sum_div,Finset.sum_neg_distrib,hh,neg_neg]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hi))

lemma residual_sum (z:Fin k→Space d) (hsum:∑ j,z j=0) (i:Fin k) (hi:z i≠0) :
    ∑ j ∈ Finset.univ.erase i,residualVector (z i) (z j)=0 := by
  have hh : ∑ j ∈ Finset.univ.erase i,z j = -(z i) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  simp only [residualVector,Finset.sum_add_distrib,←Finset.sum_smul,
    residual_coefficient_sum z hsum i hi,one_smul,hh,neg_add_cancel]

lemma residualCoefficient_smul {s:ℝ} (hs:0<s) (z y:Space d) :
    residualCoefficient (s•z) (s•y)=residualCoefficient z y := by
  simp only [residualCoefficient,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hs,mul_pow]
  field_simp

lemma residualVector_smul {s:ℝ} (hs:0<s) (z y:Space d) :
    residualVector (s•z) (s•y)=s•residualVector z y := by
  rw [residualVector,residualCoefficient_smul hs,residualVector,smul_add,smul_comm]

lemma normalized_tuple_pair [NeZero k] {A:Fin k→Set (Space d)} (hA:MinimalOptimal A)
    (hC:9/(8*Real.pi)<value A) (hall:∀ j,gaussian d (A j)≠0)
    {i j l:Fin k} (hij:i≠j) (hil:i≠l) :
    let z := fun j=>(Real.sqrt (value A))⁻¹•centroid (A j)
    let u := residualVector (z i) (z j)
    let v := residualVector (z i) (z l)
    ‖u‖^2*‖v‖^2-⟪u,v⟫^2 ≤ (3/Real.pi)^2*‖z i‖^2*
      (1+residualCoefficient (z i) (z j))^2*(1+residualCoefficient (z i) (z l))^2 := by
  dsimp only
  have hCp : 0<value A := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  have hs : 0<(Real.sqrt (value A))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hCp)
  rw [residualVector_smul hs,residualVector_smul hs,residualCoefficient_smul hs,
    residualCoefficient_smul hs]
  have h := minimal_normalized_pair hA hC (hall i) (hall j) (hall l) hij hil
  dsimp only at h
  have hb : 0 ≤ (3/Real.pi)*(‖centroid (A i)‖/Real.sqrt (value A))*
      (1+residualCoefficient (centroid (A i)) (centroid (A j)))*
      (1+residualCoefficient (centroid (A i)) (centroid (A l))) := by
    have hj:=residualCoefficient_pos (negative_inner_of_minimal hA hij (hall i) (hall j))
    have hl:=residualCoefficient_pos (negative_inner_of_minimal hA hil (hall i) (hall l))
    positivity
  have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hb).mpr h
  rw [Real.sq_sqrt (Geometry.gram_det_nonneg _ _)] at hh
  refine hh.trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, div_pow]
  ring

end GaussianPropeller.Reduction

namespace GaussianPropeller.Reduction
variable {d k:ℕ}

lemma residual_self (z:Space d) : residualVector z z=0 := by
  by_cases hz:z=0
  · simp [hz,residualVector,residualCoefficient]
  · have hn:‖z‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    simp [residualVector,residualCoefficient,hn]

lemma residual_sum_all (z:Fin k→Space d) (hsum:∑ j,z j=0) (i:Fin k) (hi:z i≠0) :
    ∑ j,residualVector (z i) (z j)=0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),residual_sum z hsum i hi,residual_self,add_zero]

lemma residual_obtuse (z:Fin k→Space d) (hneg:Pairwise (fun j l=>⟪z j,z l⟫<0))
    (i:Fin k) (hi:z i≠0) {j l:Fin k} (hij:i≠j) (hil:i≠l) (hjl:j≠l) :
    ⟪residualVector (z i) (z j),residualVector (z i) (z l)⟫<0 := by
  rw [residual_inner hi]
  have ha:0<residualCoefficient (z i) (z j) := residualCoefficient_pos (hneg hij)
  have hb:0<residualCoefficient (z i) (z l) := residualCoefficient_pos (hneg hil)
  have hh : 0≤residualCoefficient (z i) (z j)*residualCoefficient (z i) (z l)*‖z i‖^2 := by positivity
  linarith only [hneg hjl,hh]

lemma residual_obtuse_all (z:Fin k→Space d) (hneg:Pairwise (fun j l=>⟪z j,z l⟫<0))
    (i:Fin k) (hi:z i≠0) : ∀ j l, j≠l →
    ⟪residualVector (z i) (z j),residualVector (z i) (z l)⟫≤0 := by
  intro j l hjl
  by_cases hij:i=j
  · subst j; simp [residual_self]
  by_cases hil:i=l
  · subst l; simp [residual_self]
  exact (residual_obtuse z hneg i hi hij hil hjl).le

lemma residual_coefficients_three (z:Fin k→Space d) (hsum:∑ j,z j=0)
    (hneg:Pairwise (fun j l=>⟪z j,z l⟫<0)) (i:Fin k) (hi:z i≠0)
    {j l q : Fin k} (hij:i≠j) (hil:i≠l) (hiq:i≠q) (hjl:j≠l) (hjq:j≠q) (hlq:l≠q) :
    residualCoefficient (z i) (z j)+residualCoefficient (z i) (z l)+
      residualCoefficient (z i) (z q)≤1 := by
  have hsub : ({j,l,q}:Finset (Fin k))⊆Finset.univ.erase i := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [Ne.symm hij,Ne.symm hil,Ne.symm hiq]
  have h:=Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=fun a=>residualCoefficient (z i) (z a))
    (fun a ha _ => (residualCoefficient_pos (hneg (Finset.mem_erase.mp ha).1.symm)).le)
  rw [residual_coefficient_sum z hsum i hi] at h
  simpa [Finset.sum_insert,Finset.sum_singleton,hjl,hjq,hlq,add_assoc] using h

lemma configuration_determinants (z:Fin k→Space d) (hsum:∑ j,z j=0)
    (hneg:Pairwise (fun j l=>⟪z j,z l⟫<0)) (i:Fin k) (hi:z i≠0)
    {j l q : Fin k} (hij:i≠j) (hil:i≠l) (hiq:i≠q) (hjl:j≠l) (hjq:j≠q) (hlq:l≠q)
    (hj:‖z q‖≤‖z j‖) (hl:‖z q‖≤‖z l‖) (hmin:‖z i‖≤‖z q‖)
    (hpair:∀ a b, i≠a → i≠b →
      ‖residualVector (z i) (z a)‖^2*‖residualVector (z i) (z b)‖^2-
      ⟪residualVector (z i) (z a),residualVector (z i) (z b)⟫^2≤
      (3/Real.pi)^2*‖z i‖^2*(1+residualCoefficient (z i) (z a))^2*
      (1+residualCoefficient (z i) (z b))^2) :
    (‖z q‖^2-‖z i‖^2)*(‖z j‖^2+‖z l‖^2-‖z q‖^2-2*‖z i‖^2)≤
      8*(3/Real.pi)^2*‖z i‖^2 ∧
    (3/2:ℝ)*(‖z q‖^2-‖z i‖^2)^2≤10*(3/Real.pi)^2*‖z i‖^2 := by
  let a:=residualCoefficient (z i) (z j)
  let b:=residualCoefficient (z i) (z l)
  let c:=residualCoefficient (z i) (z q)
  let u:=residualVector (z i) (z j)
  let v:=residualVector (z i) (z l)
  let w:=residualVector (z i) (z q)
  have ha:0<a := residualCoefficient_pos (hneg hij)
  have hb:0<b := residualCoefficient_pos (hneg hil)
  have hc:0<c := residualCoefficient_pos (hneg hiq)
  have hs:a+b+c≤1 := residual_coefficients_three z hsum hneg i hi hij hil hiq hjl hjq hlq
  have ha1:a^2≤1 := by nlinarith only [ha,hb,hc,hs]
  have hb1:b^2≤1 := by nlinarith only [ha,hb,hc,hs]
  have hc1:c^2≤1 := by nlinarith only [ha,hb,hc,hs]
  have hu:‖u‖^2=‖z j‖^2-a^2*‖z i‖^2 := residual_norm_sq hi
  have hv:‖v‖^2=‖z l‖^2-b^2*‖z i‖^2 := residual_norm_sq hi
  have hw:‖w‖^2=‖z q‖^2-c^2*‖z i‖^2 := residual_norm_sq hi
  have ht:‖z i‖^2≤‖z q‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin
  have hrj:‖z q‖^2≤‖z j‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hj
  have hrl:‖z q‖^2≤‖z l‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl
  have hla:=mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖z i‖)
  have hlb:=mul_le_mul_of_nonneg_right hb1 (sq_nonneg ‖z i‖)
  have hlc:=mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖z i‖)
  have hlu:‖z q‖^2-‖z i‖^2≤‖u‖^2 := by nlinarith only [hu,hla,hrj]
  have hlv:‖z q‖^2-‖z i‖^2≤‖v‖^2 := by nlinarith only [hv,hlb,hrl]
  have hlw:‖z q‖^2-‖z i‖^2≤‖w‖^2 := by nlinarith only [hw,hlc]
  have huw:⟪u,w⟫<0 := residual_obtuse z hneg i hi hij hiq hjq
  have hvw:⟪v,w⟫<0 := residual_obtuse z hneg i hi hil hiq hlq
  have huv:⟪u,v⟫<0 := residual_obtuse z hneg i hi hij hil hjl
  have hwu:⟪w,u⟫≤0 := by rw [real_inner_comm u w]; exact huw.le
  have hwv:⟪w,v⟫≤0 := by rw [real_inner_comm v w]; exact hvw.le
  have hrow := Geometry.row_two_le (fun a=>residualVector (z i) (z a))
    (residual_sum_all z hsum i hi) (residual_obtuse_all z hneg i hi) hjq.symm hlq.symm hjl
  constructor
  · exact Geometry.first_constraint_of_pair_bounds u v w ha.le hb.le hc.le hs ht hlw
      (by nlinarith only [hu,hv,hw,hla,hlb,mul_nonneg (sq_nonneg c) (sq_nonneg ‖z i‖)])
      hwu hwv hrow (hpair q j hiq hij) (hpair q l hiq hil)
  · have hu0:u≠0 := by intro he; rw [he,inner_zero_left] at huv; exact (lt_irrefl _ huv)
    have hv0:v≠0 := by intro he; rw [he,inner_zero_right] at huv; exact (lt_irrefl _ huv)
    have hw0:w≠0 := by intro he; rw [he,inner_zero_right] at huw; exact (lt_irrefl _ huw)
    exact Geometry.second_constraint_of_pair_bounds u v w hu0 hv0 hw0 ha.le hb.le hc.le hs
      ht hlu hlv hlw huv.le huw.le hvw.le (hpair j l hij hil) (hpair j q hij hiq) (hpair l q hil hiq)

end GaussianPropeller.Reduction

end OAI
end FourReductionSec


