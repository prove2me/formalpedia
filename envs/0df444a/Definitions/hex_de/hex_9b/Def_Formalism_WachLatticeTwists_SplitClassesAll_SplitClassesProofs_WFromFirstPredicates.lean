-- Prove2me | Definitions.hex_de.hex_9b.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
-- name    : Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:07.390126+00:00
-- url     : https://prove2.me/theorems/de9bfab0-e697-5225-bfc5-d1e6d43eaaa9
-- title:
--   WFrom First Predicates
-- statement:
--   Definitions and structural lemmas for WFrom First Predicates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/WFromFirstPredicates.lean

import Definitions.hex_a0.hex_e4.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWInputsStatement
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
import Definitions.hex_c9.hex_2a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_TheoremNFiveTopSplitTb
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_0d.hex_c9.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JW Polynomial
open scoped TensorProduct
end Formalism.RepresentationBoundsCohomology.SplitClassesAll


