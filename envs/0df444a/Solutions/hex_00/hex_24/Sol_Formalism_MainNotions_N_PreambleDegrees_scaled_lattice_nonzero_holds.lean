-- Prove2me | solution 1 for Formalism.MainNotions.N.PreambleDegrees.scaled_lattice_nonzero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:37.389296+00:00
-- url     : https://prove2.me/submissions/16262163-664c-4900-b134-c5223273a251

import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_e7.hex_57.Thm_Formalism_MainNotions_N_PreambleDegrees_preamble_degree_clauses
import Theorems.hex_24.hex_b6.Thm_Formalism_MainNotions_EmbeddingTypeJumps_preamble_of_degree_clauses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PreambleDegrees
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.PreambleDegrees.Loc Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.PreambleDegrees
theorem _root_.solution (D : D7) : Formalism.MainNotions.EmbeddingTypeJumps.Conclusion0 D := Formalism.MainNotions.EmbeddingTypeJumps.preamble_of_degree_clauses D (preamble_degree_clauses D)
end Formalism.MainNotions.N.PreambleDegrees
