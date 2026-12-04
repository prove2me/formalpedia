-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.levelStatement_of_adm17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:58:05.495487+00:00
-- url     : https://prove2.me/submissions/967fa066-9596-416b-8e82-506c2fa21622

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
import Theorems.hex_80.hex_8f.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_content_bound_clause
import Theorems.hex_f3.hex_3a.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_part_four_of_class_number_landherr
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
namespace Formalism.MainNotions.StandardLattice.HarishChandraReduction
theorem _root_.solution (D : D7) (Lv : LevelData D) (C3 : ℝ) (h2 : VolumeMass D) (h3 : PointsLemma D C3) (hn : ClassNumberFormula₂ D Lv)
    (hs : LandherrSmall D) : StandardLatticeProperties D Lv C3 :=
  part_four_of_class_number_landherr D Lv C3 hn hs h2 h3 (content_bound_clause D Lv)
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
