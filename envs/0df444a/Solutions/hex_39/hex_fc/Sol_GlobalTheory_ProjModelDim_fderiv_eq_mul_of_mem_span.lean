-- Prove2me | solution 1 for GlobalTheory.ProjModelDim.fderiv_eq_mul_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:50:32.090075+00:00
-- url     : https://prove2.me/submissions/3dba5c07-961e-4072-821c-4d372af699fb

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ProjModelDim
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}
namespace GlobalTheory.ProjModelDim
theorem _root_.solution {κ : Type} (θ : κ → E → ℂ) (hθ : ∀ c, Differentiable ℂ (θ c)) (c : κ) {z ξ : E}
    (hc : θ c z ≠ 0) (h0 : ∀ c', fderiv ℂ (fun w => θ c' w / θ c w) z ξ = 0) (f : E → ℂ)
    (hf : f ∈ Submodule.span ℂ (Set.range θ)) :
    DifferentiableAt ℂ f z ∧ fderiv ℂ f z ξ = fderiv ℂ (θ c) z ξ / θ c z * f z := by
  have hθz : ∀ c', fderiv ℂ (θ c') z ξ = θ c' z * (fderiv ℂ (θ c) z ξ / θ c z) := by
    intro c'
    have hq : DifferentiableAt ℂ (fun w => θ c' w / θ c w) z := by
      simp only [div_eq_mul_inv]
      exact ((hθ c') z).fun_mul (((hθ c) z).inv hc)
    have hev : θ c' =ᶠ[𝓝 z] fun w => θ c' w / θ c w * θ c w := by
      filter_upwards [((hθ c).continuous.continuousAt).eventually_ne hc] with w hw
      exact (div_mul_cancel₀ _ hw).symm
    rw [hev.fderiv_eq]
    rw [fderiv_fun_mul hq ((hθ c) z)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h0 c']
    ring
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c', rfl⟩ := hx
    refine ⟨(hθ c') z, ?_⟩
    rw [hθz c']
    ring
  | zero =>
    refine ⟨differentiableAt_const _, ?_⟩
    rw [show (0 : E → ℂ) = fun _ => (0 : ℂ) from rfl, fderiv_const_apply]
    simp
  | add x y _ _ hx hy =>
    refine ⟨hx.1.add hy.1, ?_⟩
    rw [fderiv_add hx.1 hy.1]
    simp only [_root_.add_apply, hx.2, hy.2, Pi.add_apply]
    ring
  | smul a x _ hx =>
    refine ⟨hx.1.const_smul a, ?_⟩
    rw [fderiv_const_smul hx.1 a]
    simp only [_root_.smul_apply, hx.2, Pi.smul_apply, smul_eq_mul]
    ring
end GlobalTheory.ProjModelDim
