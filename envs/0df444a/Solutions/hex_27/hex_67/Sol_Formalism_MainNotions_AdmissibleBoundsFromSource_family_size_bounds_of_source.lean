-- Prove2me | solution 1 for Formalism.MainNotions.AdmissibleBoundsFromSource.family_size_bounds_of_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:23:00.299588+00:00
-- url     : https://prove2.me/submissions/f9c92795-b4a3-43e7-886e-a343426f679b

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
namespace AdmissibleBoundsFromSource
theorem _root_.solution (gc : AdmissibleBoundsFromSource.GivC) (C1 C2 c5 CA : ℝ)
    (ha : LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm gc.C0 gc.Cg gc.cb gc.Cu gc.cT gc.CT)
    (hb : LocalBesselAndTopKernel.TheoremThreePassage Fm gc.C0 gc.Cg gc.cb gc.Cu gc.cT gc.CT C1)
    (hc : LocalBesselAndTopKernel.FamilyLowestKType Fm gc.C0 gc.Cg gc.cb gc.Cu gc.cT gc.CT C2)
    (hf : LocalBesselAndTopKernel.FamilyLocalBesselBoundWithCharacter Fm gc.C0 gc.Cg gc.cb gc.Cu gc.cT gc.CT c5 CA) : AdmissibleBoundsFromSource.FamilyThirteenthHypothesis Fm gc C1 C2 c5 CA := by
  obtain ⟨x1, H1⟩ := ha
  obtain ⟨x2, H2⟩ := hb
  obtain ⟨x3, H3⟩ := hc
  obtain ⟨x4, H4⟩ := hf
  refine ⟨max (max x1 x2) (max x3 x4), fun x hx i hy => ⟨H1 x ?_ i hy, H2 x ?_ i hy, H3 x ?_ i hy, H4 x ?_ i hy⟩⟩
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
end AdmissibleBoundsFromSource
end Formalism.MainNotions
