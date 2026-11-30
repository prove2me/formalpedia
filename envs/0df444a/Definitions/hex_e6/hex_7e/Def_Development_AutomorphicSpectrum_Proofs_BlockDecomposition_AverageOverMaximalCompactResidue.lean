-- Prove2me | Definitions.hex_e6.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidue
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidue
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:54:37.942623+00:00
-- url     : https://prove2.me/theorems/e67ee4f1-4a7b-5e5a-8bba-9e61656671c1
-- title:
--   Average Over Maximal Compact Residue
-- statement:
--   Definitions and structural lemmas for Average Over Maximal Compact Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageOverMaximalCompactResidue.lean

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.CompanionTheory.Jp.AvgRes
variable {O : Type} [CommRing O] [IsLocalRing O]
end GlobalTheory.CompanionTheory.Jp.AvgRes
end


