-- Prove2me | solution 1 for GlobalTheory.Mum.EDiv.mul_ptSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:38:10.578826+00:00
-- url     : https://prove2.me/submissions/490259e8-0688-41d6-88cd-2cadb4455f11

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_2f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamValTauAdd
import Definitions.hex_46.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOriginOneOfGenericOriginDomain
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoGenericOriginOneTautologicalBase
import Definitions.hex_16.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackPeriodConstantsMultiplicative
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointNthMultipleGaloisFixedPoint
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_23.Thm_GlobalTheory_LevelExpansion_val_comp
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_Mum_Canon_isLB
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_TorusGrading_val_comp
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EDiv
open GlobalTheory.TorusExt ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {O : Type} [Ring O] [StarRing O] [Module O D.X]
variable (hG : GlobalFnsSt) (oa : D.OAct O)
namespace GlobalTheory.Mum.EDiv
theorem _root_.solution (a a' : O) (g : GtPtF D F) : ptSmul hG oa (a * a') g = ptSmul hG oa a (ptSmul hG oa a' g) := by
  have := oa.onB.hom a'
  have := oa.onB.hom (star a)
  refine gt_ext_val (by rw [ptSmul_b, ptSmul_b, ptSmul_b, oa.onB.map_mul, Category.assoc]) fun χ y J hJ => ?_
  rw [ptSmul_val hG oa _ _ χ hJ, ptSmul_val hG oa _ _ χ hJ, ptSmul_val hG oa _ _ _ hJ,
    IsRos.val_comp hG D.P.isAb D.P.isLB (by rw [star_mul, oa.onB.map_mul]) (oa.onB.map_mul a a')
      (ptRos_isRos hG oa (a * a')) (ptRos_isRos hG oa a) (ptRos_isRos hG oa a') hJ,
    ptSmul_b, cPoint_act oa, star_mul, mul_smul, _root_.mul_assoc]
end GlobalTheory.Mum.EDiv
