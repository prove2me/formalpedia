-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.lemma_d_skeleton_four
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:02:29.252437+00:00
-- url     : https://prove2.me/submissions/808229e1-b374-4203-a1e0-c38da734f53c

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_4d.hex_c5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PathEqOfContentSequence
import Definitions.hex_54.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_AntitoneShapes
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Definitions.hex_1e.hex_53.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_MeasureSwapInvariant
import Definitions.hex_c7.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LemmaDSkeletonFour
import Theorems.hex_36.hex_0a.Thm_Formalism_CohomologicalDescent_LC_LemmaDSkeleton4_of
import Theorems.hex_cb.hex_7a.Thm_Formalism_CohomologicalDescent_LC_columns_from_pieri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution : LemmaDSkeleton4 := by
  exact LemmaDSkeleton4_of columns_from_pieri
