-- Prove2me | Definitions.hex_2a.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_BlockLowerRightMulBlockMatrix
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_BlockLowerRightMulBlockMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:55:16.485773+00:00
-- url     : https://prove2.me/theorems/2a15bbdb-eb64-52d8-9256-17f1940ad62a
-- title:
--   Block Lower Right Mul Block Matrix
-- statement:
--   Definitions and structural lemmas for Block Lower Right Mul Block Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/BlockLowerRightMulBlockMatrix.lean

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.StdUnn
namespace PositivityTheory.Rg.Sw.Glob.Gen2H
section Ring
variable {R : Type} [CommRing R] {n : ℕ}
end Ring
section Field
variable {k : Type} [Field k] {n : ℕ}
end Field
end PositivityTheory.Rg.Sw.Glob.Gen2H
namespace PositivityTheory.Rg.Sw.Glob
open Gen2H
end PositivityTheory.Rg.Sw.Glob


