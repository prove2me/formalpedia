-- Prove2me | Definitions.hex_e5.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieGeneratorsGlRelations
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieGeneratorsGlRelations
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:14:48.208164+00:00
-- url     : https://prove2.me/theorems/e5cfb7de-1d29-58da-88f5-393a17e8baa2
-- title:
--   Lie Generators Gl Relations
-- statement:
--   Definitions and structural lemmas for Lie Generators Gl Relations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieGeneratorsGlRelations.lean

import Mathlib
import Definitions.hex_c8.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JBConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.LinRed GlobalTheory.CompanionTheory.GLK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.GLK.Pair
section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A]
end Ring
section Main
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def eP (D : Mat n → Module.End ℂ V) (Z : Mat n) : Module.End ℂ V :=
  (1 / 2 : ℂ) • (D Z - Complex.I • D (Complex.I • Z))
def fP (D : Mat n → Module.End ℂ V) (Z : Mat n) : Module.End ℂ V :=
  (1 / 2 : ℂ) • (D Z + Complex.I • D (Complex.I • Z))
variable {D : Mat n → Module.End ℂ V}
end Main
end GlobalTheory.CompanionTheory.GLK.Pair
end


