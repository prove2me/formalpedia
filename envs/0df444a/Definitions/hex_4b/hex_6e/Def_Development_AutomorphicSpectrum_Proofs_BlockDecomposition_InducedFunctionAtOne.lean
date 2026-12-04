-- Prove2me | Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:20:45.672407+00:00
-- url     : https://prove2.me/theorems/4b6ed053-e188-5446-9015-0929fdcf845f
-- title:
--   Induced Function At One
-- statement:
--   Definitions and structural lemmas for Induced Function At One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionAtOne.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.ModelS
end GlobalTheory.CompanionTheory.ModelS


