-- Prove2me | solution 1 for GlobalTheory.ThetaSquareIntegrable.posDef_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:53.555112+00:00
-- url     : https://prove2.me/submissions/912a789a-23ac-4b8e-9e91-8003377a8999

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_69.hex_19.Thm_GlobalTheory_ThetaAH_hermForm_pullback
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open GlobalTheory GlobalTheory.ThetaSquareIntegrable
namespace GlobalTheory.ThetaSquareIntegrable
theorem _root_.solution {g : ℕ} {τ h : Matrix (Fin g) (Fin g) ℂ} (hp : (τ.map Complex.im).PosDef) (hh : IsUnit h.det) :
    (hᵀ * ((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) * h.map (starRingEnd ℂ)).IsHermitian ∧
    ∀ z : Fin g → ℂ, z ≠ 0 →
      0 < (hermForm (hᵀ * ((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) * h.map (starRingEnd ℂ)) z z).re := by
  set Y := τ.map Complex.im with hY
  have hi : (Y⁻¹).PosDef := hp.inv
  refine ⟨?_, fun z hz => ?_⟩
  · have h1 : ((Y⁻¹).map (fun x : ℝ => (x : ℂ))).IsHermitian := by
      ext i j
      have := hi.isHermitian.apply i j
      simp only [star_trivial] at this
      simp [this]
    have h2 : h.map (starRingEnd ℂ) = (hᵀ)ᴴ := by ext i j; simp
    rw [h2]
    exact Matrix.isHermitian_mul_mul_conjTranspose _ h1
  · rw [GlobalTheory.ThetaAH.hermForm_pullback]
    have hw : h *ᵥ z ≠ 0 := fun e => hz (Matrix.eq_zero_of_mulVec_eq_zero hh.ne_zero e)
    generalize h *ᵥ z = u at hw
    have gen : (u ⬝ᵥ (Y⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ star u).re =
        (fun i => (u i).re) ⬝ᵥ Y⁻¹ *ᵥ (fun i => (u i).re) + (fun i => (u i).im) ⬝ᵥ Y⁻¹ *ᵥ (fun i => (u i).im) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [gen]
    have p0 : ∀ v : Fin g → ℝ, 0 ≤ v ⬝ᵥ Y⁻¹ *ᵥ v := fun v => by simpa using hi.posSemidef.dotProduct_mulVec_nonneg v
    have p1 : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < v ⬝ᵥ Y⁻¹ *ᵥ v := fun v hv => by simpa using hi.dotProduct_mulVec_pos hv
    by_cases hr : (fun i => (u i).re) = 0
    · have : (fun i => (u i).im) ≠ 0 := fun e => hw (funext fun i => Complex.ext (congrFun hr i) (congrFun e i))
      exact add_pos_of_nonneg_of_pos (p0 _) (p1 _ this)
    · exact add_pos_of_pos_of_nonneg (p1 _ hr) (p0 _)
end GlobalTheory.ThetaSquareIntegrable
