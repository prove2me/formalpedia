-- Prove2me | Definitions.hex_1c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscreteSeriesWithDegree
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscreteSeriesWithDegree
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:38:06.481392+00:00
-- url     : https://prove2.me/theorems/1c7dd9c5-7cce-5597-95f5-1eef67bbb9ef
-- title:
--   Discrete Series With Degree
-- statement:
--   Definitions and structural lemmas for Discrete Series With Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DiscreteSeriesWithDegree.lean

import Mathlib
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.BasicNotions Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Published
def DiscreteSeriesWithDegree : Prop :=
  ∀ (c : CDHaar) (n P Q : ℕ) (ε : Fin n → Bool) (F : SignFrame ε P Q) (lam : Fin n → ℝ), IsHCParam lam →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsHCDS ε lam π ∧ IsFdeg (cdMeasure c F) π (dimV lam)
end GlobalTheory.Published
namespace GlobalTheory.FormalDegreeFromClassification
open GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
end GlobalTheory.FormalDegreeFromClassification


