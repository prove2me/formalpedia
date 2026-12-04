-- Prove2me | solution 1 for CompanionTheory.PieriExpansion.poulsen_discrete_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:58.73448+00:00
-- url     : https://prove2.me/submissions/20459491-6ebc-4a28-9814-f776b14ff3c9

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_23.hex_46.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_DecSender
import Definitions.hex_4a.hex_1d.Def_CompanionTheory_AutomorphicTheory_RankOneEstimates_RankOne
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_27.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_HarishChandraFormalDegree
import Definitions.hex_60.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyclicVectors
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
import Theorems.hex_a1.hex_f2.Thm_CompanionTheory_D_gk_Poul_poulsen_smooth_vectors_dense
import Theorems.hex_81.hex_aa.Thm_GlobalTheory_isDS_of_isDG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
open CompanionTheory CompanionTheory.PieriExpansion
namespace CompanionTheory.PieriExpansion
theorem _root_.solution : PoulsenG := fun k r ε mu mu' R R' h h' =>
  CompanionTheory.D.gk.Poul.poulsen_smooth_vectors_dense k r ε mu mu' R R' (GlobalTheory.isDS_of_isDG h) (GlobalTheory.isDS_of_isDG h')
end CompanionTheory.PieriExpansion
