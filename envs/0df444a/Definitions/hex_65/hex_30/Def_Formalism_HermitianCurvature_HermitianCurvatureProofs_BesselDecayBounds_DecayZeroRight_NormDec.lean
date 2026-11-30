-- Prove2me | Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:11:07.238714+00:00
-- url     : https://prove2.me/theorems/65308748-883b-5387-848a-6741b452e372
-- title:
--   Norm Dec
-- statement:
--   Definitions and structural lemmas for Norm Dec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
def NormInvP : Prop :=
  ∀ k r : ℕ, (∀ x ∈ UH (Hpk k r), Formalism.FourierDecayAlt.B.gN x⁻¹ = Formalism.FourierDecayAlt.B.gN x ∧ 1 ≤ Formalism.FourierDecayAlt.B.gN x) ∧
    ∀ x y : Formalism.FourierDecayAlt.B.Mat k r, Formalism.FourierDecayAlt.B.gN (x * y) ≤ Formalism.FourierDecayAlt.B.gN x * Formalism.FourierDecayAlt.B.gN y
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def DecBd (σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)) (a : ℝ) (u' u : H) : Prop :=
  ∃ C : ℝ, ∀ x ∈ UH (Hpk k r), ‖⟪u', σ x u⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN x ^ (-a)
def DiagonalMatrixCoefficientPowerDecay (σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)) (w0 : H) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x ∈ UH (Hpk k r), ‖⟪w0, σ x w0⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN x ^ (-a)
variable [CompleteSpace H] {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
end Formalism.MainNotions.InverseNormDecayBounds


