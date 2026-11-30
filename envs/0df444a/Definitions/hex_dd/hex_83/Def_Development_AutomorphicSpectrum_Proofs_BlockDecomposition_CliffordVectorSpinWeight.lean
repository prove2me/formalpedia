-- Prove2me | Definitions.hex_dd.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeight
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:08.522259+00:00
-- url     : https://prove2.me/theorems/dd83e94a-7493-58a1-a7cc-091b7b69f76f
-- title:
--   Clifford Vector Spin Weight
-- statement:
--   Definitions and structural lemmas for Clifford Vector Spin Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordVectorSpinWeight.lean

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
namespace GlobalTheory.CompanionTheory.RealCount
end GlobalTheory.CompanionTheory.RealCount


