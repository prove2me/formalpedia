-- Prove2me | solution 1 for GlobalTheory.UnitPsi.rescale_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:33.999956+00:00
-- url     : https://prove2.me/submissions/097bd615-086b-4ce2-b204-a26a98d42f04

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionOfHomomorphismStatement
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescalePsiEvenTauBimultIffStatement
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomEvenDefectBimultiplicativePeriods
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfRankOne
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleTauBimultExistsStatement
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionLiftUnitsStatement
import Definitions.hex_0a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiScalingIntegralRescaleStatement
import Definitions.hex_c7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleEvenBimultExists
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.UnitPsi
namespace GlobalTheory.UnitPsi
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (g : D.X → (FractionRing R)ˣ) (g' : (GlobalTheory.PolDeg.rescale D g).X → (FractionRing R)ˣ) :
    GlobalTheory.PolDeg.rescale (GlobalTheory.PolDeg.rescale D g) g' = GlobalTheory.PolDeg.rescale D (fun χ => g' χ * g χ) := by
  unfold GlobalTheory.PolDeg.rescale
  congr 1
  funext χ
  unfold GlobalTheory.UU.scaleGen
  congr 1
  funext j
  have hu : unitOn (g' χ * g χ) = unitOn (g' χ) * unitOn (g χ) := map_mul _ _ _
  change _ * (_ * (D.psi χ).s j) = _
  rw [hu, map_mul, _root_.mul_assoc]
end GlobalTheory.UnitPsi
