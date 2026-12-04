-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.theorem_three_family_of_formal_degree_input
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:09.632485+00:00
-- url     : https://prove2.me/submissions/4b5a8a26-2690-485b-bcbd-0ddb106a05d9

import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Theorems.hex_11.hex_51.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_theorem_three_family_of_formal_degree
import Theorems.hex_a8.hex_82.Thm_Formalism_MainNotions_RT_hcFormalDegree_of_R


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.StandardLattice.HarishChandraReduction
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.StandardLattice.HarishChandraReduction
theorem _root_.solution (C3 : ℝ) (hC3 : 1 ≤ C3) (hHC : RT.HCFdegR) (hL : DiscreteSeriesWeylDimension.LowKMultOne) :
    FamilyTheoremThreeGeneral Fm C3 :=
  theorem_three_family_of_formal_degree Fm C3 hC3 (fun x i => RT.hcFormalDegree_of_R hHC (Fm.D x i)) hL
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
