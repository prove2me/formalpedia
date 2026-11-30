-- Prove2me | Definitions.hex_06.hex_fa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalDegreeOfParameter_d2178a63633c123c
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalDegreeOfParameter_d2178a63633c123c
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:45:18.707091+00:00
-- url     : https://prove2.me/theorems/06fa7c21-5a23-4369-8830-34bd70b43810
-- title:
--   Formal Degree Of Parameter
-- statement:
--   Definitions and structural lemmas for Formal Degree Of Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/FormalDegreeOfParameter.lean

import Mathlib
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureFrame
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.IndefiniteRowSideFullHecke.SignatureFrame
noncomputable section
namespace GlobalTheory.Published
def FormalDegreeOfParameter : Prop :=
  ∀ (c : CDHaar) (n P Q : ℕ) (ε : Fin n → Bool) (F : SignFrame ε P Q) (lam : Fin n → ℝ), IsHCParam lam →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
      IsHCDS ε lam π → IsFdeg (cdMeasure c F) π (dimV lam)
end GlobalTheory.Published
end


