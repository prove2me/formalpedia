-- Prove2me | Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:12.981482+00:00
-- url     : https://prove2.me/theorems/fc567b39-bfd8-5290-b8c1-b9f411f86e15
-- title:
--   Ffg Zero Of Int
-- statement:
--   Definitions and structural lemmas for Ffg Zero Of Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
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
def ffg_IsSq {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool)
    (σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  Nontrivial H ∧ IsURepOn (UJset ε) σ' ∧ IsIrredOn (UJset ε) σ' ∧ IsSqIntOn ε σ'
def ffg_Equiv {n : ℕ} {H' H : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ε : Fin n → Bool) (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H'))
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∃ U : H' ≃ₗᵢ[ℂ] H, ∀ g ∈ UJset ε, ∀ v : H', U (σ' g v) = σ g (U v)
def QOrth : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool),
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), ffg_IsSq ε σ' → ∃ d : ℝ, IsFdeg (Formalism.REAL.muG ε) σ' d) ∧
    ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H'))
      (H'' : Type) [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']
      (σ'' : Matrix (Fin n) (Fin n) ℂ → (H'' →L[ℂ] H'')), ffg_IsSq ε σ' → ffg_IsSq ε σ'' → ¬ ffg_Equiv ε σ' σ'' →
      ∀ (a b : H') (a' b' : H''), ∫ g, coefOn σ' a b g * star (coefOn σ'' a' b' g) ∂(Formalism.REAL.muG ε) = 0
def FCharOther (χ : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℂ) : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (E : H →L[ℂ] H), Formalism.QuantumDeterminants.IsHCParam lam → IsDS ε lam σ →
    IsOrthProjOnto E (lowKSub ε lam σ) →
    ∀ Ψ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H), ff_Sph ε σ Ψ → ff_Compr ε E Ψ → ff_Eig ε (χ n lam) Ψ → ff_DSSum ε Ψ →
    ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      (π' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')), ffg_IsSq ε π' → ∀ (x y : H) (a b : H'),
      ∫ g, ⟪x, Ψ (umat g) y⟫_ℂ * star (coefOn π' a b g) ∂(Formalism.REAL.muG ε) ≠ 0 → ff_HasInfChar ε π' (χ n lam)
def FKTypeOther : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (E : H →L[ℂ] H), Formalism.QuantumDeterminants.IsHCParam lam → IsDS ε lam σ →
    IsOrthProjOnto E (lowKSub ε lam σ) →
    ∀ Ψ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H), ff_Sph ε σ Ψ → ff_Compr ε E Ψ → ff_DSSum ε Ψ →
    ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
      (π' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')), ffg_IsSq ε π' → ∀ (x y : H) (a b : H'),
      ∫ g, ⟪x, Ψ (umat g) y⟫_ℂ * star (coefOn π' a b g) ∂(Formalism.REAL.muG ε) ≠ 0 →
      ∃ S : Submodule ℂ H', IsKTypeOf ε π' (Formalism.QuantumDeterminants.lowK ε lam) S
section SlopeTestRemainingChoices
variable {n : ℕ} {ε : Fin n → Bool}
def ffg_CoefOf {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (φ : Formalism.REAL.UJ ε → ℂ) : Prop :=
  ∃ v w : H, φ = coefOn σ v w
def ffg_Other {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ε : Fin n → Bool)
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (φ : Formalism.REAL.UJ ε → ℂ) : Prop :=
  ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
    (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) (v w : H'),
    ffg_IsSq ε σ' ∧ ¬ ffg_Equiv ε σ' σ ∧ φ = coefOn σ' v w
end SlopeTestRemainingChoices
end Formalism.MainNotions.LeviCoordinates
end


