-- Prove2me | solution 1 for Formalism.MainNotions.LatticeIndexAndWeightTheory.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:37:06.130462+00:00
-- url     : https://prove2.me/submissions/7be794f2-e12c-4a2b-a2ab-41a8c24a5ffc

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_ce.hex_e4.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_norm_bound_family_of_theorem
import Theorems.hex_54.hex_1f.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_norm_bound_family_of_theorem
import Theorems.hex_7a.hex_5d.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_norm_bound_family_of_theorem
import Theorems.hex_a7.hex_48.Thm_Formalism_MainNotions_under_b
import Theorems.hex_a8.hex_98.Thm_Formalism_MainNotions_family_mass_bound_of_source
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace LatticeIndexAndWeightTheory
theorem _root_.solution (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (hCl : 2 < sCl Fm) (hC' : 1 ≤ sC' Fm)
    (p2a : PX.TwoAgF Fm) (pExp : PX.ExpF Fm) (pId : PX.IdCellF Fm) (familyVolumeLowerBound : PX.FamilyVanishingCondition Fm)
    (pCells : PX.CellsF Fm At) (pSize : PX.SizeF Fm) (pVol : PX.MassVolGF Fm) (pDu : PX.DuMassF Fm)
    (lSchur : LatticeIndexAndWeightTheory.adm8) (lMink : LatticeIndexAndWeightTheory.adm5) (familyMassRatio : LatticeIndexAndWeightTheory.FamilyMassFirstHypothesis Fm) (familyMassSecondLine : LatticeIndexAndWeightTheory.FamilyMassSecondHypothesis Fm)
    (h71 : ∀ Cg cb Cu cT CT C0 : ℝ, FrobeniusProjectedBounds.ConclusionF1 Fm At Cg cb Cu cT CT C0)
    (h28b1 : ∀ Cg cb Cu cT CT C0 : ℝ, VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 1)
    (h28b2 : VanishingOnXAndXPlusMass.Conclusion2Family Fm) (h28b3 : VanishingOnXAndXPlusMass.Conclusion3Family Fm) (familyMassExponential : LatticeIndexAndWeightTheory.FamilyMassLatticeBound Fm) : LatticeIndexAndWeightTheory.AdmF Fm At :=
  ⟨fun _ _ _ _ _ _ => under_b Fm p2a _ _ _ _ _ _ (fun _ _ h => h),
    fun Cg cb Cu cT CT C0 Cθ C1 => by
      obtain ⟨cq, Cq, CH, hcq, hCq, h⟩ := pSize Cg cb Cu cT CT C0 Cθ
      exact ⟨cq, Cq, CH, hcq, hCq, h C1⟩,
    fun C0 Cg cb Cu cT CT => OwnEv.mono (fun _ _ _ _ hh hy => ⟨hh.1 ⟨hy.2.1, hy.1, hy.2.2⟩, hh.2 ⟨hy.2.1, hy.1, hy.2.2⟩⟩)
      (OwnEv.and (pExp CT C0 Cg cb Cu cT) (pId CT C0 Cg cb Cu cT)),
    lMink, LatticeIndexAndWeightTheory.norm_bound_family_of_theorem Fm At h71, pCells, lSchur, familyMassRatio, familyMassSecondLine, family_mass_bound_of_source Fm hCl hC' h28b1, pVol, h28b2, h28b3,
    fun _ _ _ _ _ _ => under_b Fm familyVolumeLowerBound _ _ _ _ _ _ (fun _ _ h => h), pDu, familyMassExponential⟩
end LatticeIndexAndWeightTheory
end Formalism.MainNotions
