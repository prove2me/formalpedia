-- Prove2me | Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:28.208972+00:00
-- url     : https://prove2.me/theorems/5ef6c932-ab7f-53b1-a6fa-c4b82f135f71
-- title:
--   Left Partial Fourier Twisted Integral
-- statement:
--   Definitions and structural lemmas for Left Partial Fourier Twisted Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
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
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def J (ψ : AddChar F Circle) (p : Matrix (Fin 2) (Fin 2) F → ℂ) (t : F × F × F) : ℂ :=
  p !![t.1, t.2.1; t.2.2, 1] * (ψ (-(t.2.1 + t.2.2)) : ℂ)
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice


