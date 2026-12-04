-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.familyRestriction_of_harishChandra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:32:31.464324+00:00
-- url     : https://prove2.me/submissions/5ee3ff7b-8565-4260-895a-61362c7be9f8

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
import Theorems.hex_ff.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_discrete_series_statement
import Theorems.hex_64.hex_2f.Thm_Formalism_MainNotions_StandardLattice_weylForK_holds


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
theorem _root_.solution (hHC : ∀ x (i : Fm.Ix x), Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.HCFormalDegree (Fm.D x i))
    (hL : DiscreteSeriesWeylDimension.LowKMultOne) (hE : DiscreteSeriesWeylDimension.DiscreteSeriesExists) : FamilySigmaDegreeTwoSidedBound Fm :=
  fun x i => Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.discrete_series_statement (Fm.D x i) (Fm.ties x i).cdScale_tie (Fm.ties x i).dsig_tie (hHC x i)
    weylForK_holds hL hE
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
