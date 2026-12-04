-- Prove2me | Definitions.hex_e2.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerProductHermitianForm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerProductHermitianForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:21:45.708798+00:00
-- url     : https://prove2.me/theorems/e26e659d-5a73-57e4-b5dd-7272eb0870e1
-- title:
--   L2 Inner Product Hermitian Form
-- statement:
--   Definitions and structural lemmas for L2 Inner Product Hermitian Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/L2InnerProductHermitianForm.lean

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
noncomputable section
namespace GlobalTheory.CompanionTheory.ModelS.L2InnerProduct
section
variable {n : ℕ} [MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Fin n) ℂ)]
  (κ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure κ]
end
end GlobalTheory.CompanionTheory.ModelS.L2InnerProduct


