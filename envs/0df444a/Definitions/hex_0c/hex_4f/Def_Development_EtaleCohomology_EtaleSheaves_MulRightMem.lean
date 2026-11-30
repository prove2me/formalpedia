-- Prove2me | Definitions.hex_0c.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_MulRightMem
-- name    : Development_EtaleCohomology_EtaleSheaves_MulRightMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:54.59113+00:00
-- url     : https://prove2.me/theorems/0c4faefd-20dd-547c-b3a3-1020e2e5ee0b
-- title:
--   Mul Right Mem
-- statement:
--   Definitions and structural lemmas for Mul Right Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
namespace LateralTheory.E.LZIdemPowProof
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
end LateralTheory.E.LZIdemPowProof


