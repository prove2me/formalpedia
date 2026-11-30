-- Prove2me | Definitions.hex_31.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStable
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:24:57.17182+00:00
-- url     : https://prove2.me/theorems/31b548e4-d018-5351-8495-ffc1e76fdc36
-- title:
--   Closed Cell Right Stable
-- statement:
--   Definitions and structural lemmas for Closed Cell Right Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedCellRightStable.lean

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO Topology
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
variable {k : Type} [Field k]
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
end


