-- Prove2me | Definitions.hex_7b.hex_09.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FormalDegreeOfSchurOrth
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FormalDegreeOfSchurOrth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:05.636956+00:00
-- url     : https://prove2.me/theorems/7b096cb0-8c56-5276-acc0-973e710eda87
-- title:
--   Formal Degree Of Schur Orth
-- statement:
--   Definitions and structural lemmas for Formal Degree Of Schur Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FormalDegreeOfSchurOrth.lean

import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def FConvEig (χ : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℂ) : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (E : H →L[ℂ] H), Formalism.QuantumDeterminants.IsHCParam lam → IsDS ε lam σ →
    IsOrthProjOnto E (lowKSub ε lam σ) →
    ∀ Ψ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H), ff_Sph ε σ Ψ → ff_Compr ε E Ψ → ff_Eig ε (χ n lam) Ψ → ff_DSSum ε Ψ →
    ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      (π' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')), ffg_IsSq ε π' → ∀ (x y : H) (a b : H'),
      ∃ F : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
        (∀ g₀ : Formalism.REAL.UJ ε, F (umat g₀) =
          ∫ g, ⟪x, Ψ (umat (g * g₀)) y⟫_ℂ * star (coefOn π' a b g) ∂(Formalism.REAL.muG ε)) ∧
        ∀ (k : ℕ), ∀ g ∈ UJset ε, gelfandOp ε k F g = χ n lam k * F g
section Congr
variable {n : ℕ} {ε : Fin n → Bool}
end Congr
end Formalism.MainNotions.LeviCoordinates
end


