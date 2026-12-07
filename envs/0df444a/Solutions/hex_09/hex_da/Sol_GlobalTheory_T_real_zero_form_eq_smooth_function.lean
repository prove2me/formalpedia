-- Prove2me | solution 1 for GlobalTheory.T.real_zero_form_eq_smooth_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:34:48.44629+00:00
-- url     : https://prove2.me/submissions/45aff687-df9b-4761-afa5-e8b0fc8cb46f

import Mathlib
import Definitions.hex_82.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealZeroFormEqSmoothFunction
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealZeroFormEqSmoothFunctionStatement
import Theorems.hex_0c.hex_ae.Thm_GlobalTheory_CxForm_IsRegVar_exists_cInfAt_of_isRealForm_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (D : ℕ) (h : IsRegVar p D) (σ : k →+* ℂ) (α : (h.atlas σ).Fld), (h.atlas σ).IsRealForm 0 α → ∃ t : CxPts p σ → ℝ, (∀ y, CInfAt t y) ∧ α = (h.atlas σ).fn t := by
  first | exact @GlobalTheory.CxForm.IsRegVar.exists_cInfAt_of_isRealForm_zero | exact GlobalTheory.CxForm.IsRegVar.exists_cInfAt_of_isRealForm_zero | (intros; apply GlobalTheory.CxForm.IsRegVar.exists_cInfAt_of_isRealForm_zero <;> assumption)
end _root_.GlobalTheory.T
