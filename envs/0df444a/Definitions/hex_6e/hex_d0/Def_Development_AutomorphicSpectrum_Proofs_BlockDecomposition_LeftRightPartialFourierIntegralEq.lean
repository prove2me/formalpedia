-- Prove2me | Definitions.hex_6e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:54.471886+00:00
-- url     : https://prove2.me/theorems/6ed00840-654a-5244-9196-1a9f293eb4dd
-- title:
--   Left Right Partial Fourier Integral Eq
-- statement:
--   Definitions and structural lemmas for Left Right Partial Fourier Integral Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftRightPartialFourierIntegralEq.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end D
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini


