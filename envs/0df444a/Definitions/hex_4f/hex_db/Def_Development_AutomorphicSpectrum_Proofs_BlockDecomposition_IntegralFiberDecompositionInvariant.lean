-- Prove2me | Definitions.hex_4f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:41:53.785144+00:00
-- url     : https://prove2.me/theorems/4fdb9c2d-a934-549c-b359-d2b8ebea8662
-- title:
--   Integral Fiber Decomposition Invariant
-- statement:
--   Definitions and structural lemmas for Integral Fiber Decomposition Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralFiberDecompositionInvariant.lean

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.LocVan.NormaliserAbs
end GlobalTheory.CompanionTheory.LocVan.NormaliserAbs


