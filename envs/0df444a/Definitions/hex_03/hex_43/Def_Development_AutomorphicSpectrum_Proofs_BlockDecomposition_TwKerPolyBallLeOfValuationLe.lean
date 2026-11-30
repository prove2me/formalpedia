-- Prove2me | Definitions.hex_03.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerPolyBallLeOfValuationLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerPolyBallLeOfValuationLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:48:31.360292+00:00
-- url     : https://prove2.me/theorems/03436e19-de49-5368-a11b-d058cd758778
-- title:
--   Tw Ker Poly Ball Le Of Valuation Le
-- statement:
--   Definitions and structural lemmas for Tw Ker Poly Ball Le Of Valuation Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwKerPolyBallLeOfValuationLe.lean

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
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier ValuativeRel
open scoped Topology
namespace GlobalTheory.CompanionTheory.MirFourier
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
end GlobalTheory.CompanionTheory.MirFourier
end


