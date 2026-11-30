-- Prove2me | Definitions.hex_b7.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumTwOrbitEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumTwOrbitEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:48:56.993849+00:00
-- url     : https://prove2.me/theorems/b7e5a59f-d0be-5ce4-be42-615b6d19b4b4
-- title:
--   Sum Tw Orbit Eq Zero
-- statement:
--   Definitions and structural lemmas for Sum Tw Orbit Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumTwOrbitEqZero.lean

import Mathlib
import Definitions.hex_c1.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyBall
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier ValuativeRel
open scoped Topology
noncomputable section
namespace GlobalTheory.CompanionTheory.FiniteFourier
open GlobalTheory.CompanionTheory.TwistedAverage
end GlobalTheory.CompanionTheory.FiniteFourier


