-- Prove2me | solution 1 for Formalism.BehrendSets.FinalE.trivStab
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:28:46.265446+00:00
-- url     : https://prove2.me/submissions/7b57c5c9-f409-4bb4-af8a-aad477e2cbd8

import Definitions.hex_c5.hex_8b.Def_Formalism_BehrendSets_BehrendVariance_TwoPowDvdPowTwoPowSubOne
import Definitions.hex_8f.hex_7e.Def_Formalism_BehrendSets_BehrendVariance_TwoLeCastOfTwoLe
import Definitions.hex_fd.hex_e3.Def_Formalism_BehrendSets_BehrendVariance_SpaceFreeOfBehrendFree
import Definitions.hex_7c.hex_31.Def_Formalism_BehrendSets_BehrendVariance_MemWindowIff
import Definitions.hex_a1.hex_aa.Def_Formalism_BehrendSets_BehrendVariance_TotientLeOfIsPrimitiveRoot
import Definitions.hex_bc.hex_f9.Def_Formalism_BehrendSets_BehrendVariance_ProdDimVNeZero
import Definitions.hex_44.hex_26.Def_Formalism_BehrendSets_BehrendVariance_CoeffPowEqZeroOfLt
import Definitions.hex_e8.hex_58.Def_Formalism_BehrendSets_FinalE
import Theorems.hex_68.hex_1e.Thm_Formalism_BehrendSets_trivStab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BehrendSets Formalism.BehrendSets.FinalE
open Formalism.BehrendSets
namespace Formalism.BehrendSets.FinalE
theorem _root_.solution : TrivStab := Formalism.BehrendSets.trivStab
end Formalism.BehrendSets.FinalE
