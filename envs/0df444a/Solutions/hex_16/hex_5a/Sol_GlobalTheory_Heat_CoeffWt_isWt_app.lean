-- Prove2me | solution 1 for GlobalTheory.Heat.CoeffWt.isWt_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:11:02.393935+00:00
-- url     : https://prove2.me/submissions/47bb9bd6-a8d5-4f9b-b431-2b90a5c974ed

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_f9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRaynaudTorusWeightFunctionInvariantFieldStatement
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AwayToAwayRightEqOfComp
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_91.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudTorusWeightZeroInvariantFieldCoeffs
import Theorems.hex_67.hex_f5.Thm_GlobalTheory_Heat_CoeffWt_valR_app
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_CoordAdd_pt_ext
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_CoordToExt_c_zero
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_e2.hex_2b.Thm_GlobalTheory_GeneratorLaw_pt_ext
import Theorems.hex_30.hex_bb.Thm_GlobalTheory_GroupGlue_pt_ext
import Theorems.hex_84.hex_db.Thm_GlobalTheory_Heat_WtAlg_c_zero
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_65.hex_38.Thm_GlobalTheory_Reg_VecEig_pt_ext
import Theorems.hex_2f.hex_e6.Thm_GlobalTheory_TorusModel_isPull_iff
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_TorusModel_pt_ext
import Theorems.hex_70.hex_b5.Thm_GlobalTheory_UU_RedAdd_pt_ext
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_e2.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_c_zero
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.CoeffWt
open GlobalTheory.ZH.CrdCalc (valR_res valR_spMap)
open ReciprocityTheory.ChartRestriction.G.Chart (sp)
open TrivSqZeroExt (inl inr)
open GlobalTheory.TorusModel (cv pt_ext isPull_iff)
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa)
namespace GlobalTheory.Heat.CoeffWt
theorem _root_.solution (V : Q.P.A.left.Opens) (g : Γ(Q.P.A.left, V)) :
    IsWt Y 0 (Y.q.left ⁻¹ᵁ V) ((Y.q.left.app V).hom g) := by
  intro S _ φ x x' c a a' ha ha' hV hV' hq hc
  have e : a' ≫ Y.q.left = a ≫ Y.q.left := by
    subst ha ha'
    exact congrArg (fun q => q.left) hq
  rw [valR_app _ _ _ hV', valR_app _ _ _ hV, e, WtAlg.c_zero x x' c hc, Units.val_one, _root_.one_mul]
end GlobalTheory.Heat.CoeffWt
