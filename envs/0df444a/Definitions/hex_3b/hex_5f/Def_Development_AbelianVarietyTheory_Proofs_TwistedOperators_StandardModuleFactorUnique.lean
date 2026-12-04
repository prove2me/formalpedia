-- Prove2me | Definitions.hex_3b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardModuleFactorUnique
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardModuleFactorUnique
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:13.677018+00:00
-- url     : https://prove2.me/theorems/3b5ff376-cff8-5a33-8166-2f75790fe055
-- title:
--   Standard Module Factor Unique
-- statement:
--   Definitions and structural lemmas for Standard Module Factor Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardModuleFactorUnique.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_85.hex_cd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_StandardModuleConstituents
import Definitions.hex_83.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalInvariantSubspace
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace GlobalTheory.StdMult
variable {n : ℕ} {ε : Fin n → Bool}
section Transport
variable {H H' K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
def toReal (U : H ≃ₗᵢ[ℂ] H') : H ≃L[ℝ] H' :=
  { U.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := U.continuous
    continuous_invFun := U.symm.continuous }
variable (U : H ≃ₗᵢ[ℂ] H') (hU : ∀ g ∈ UJset ε, ∀ v, U (ρ g v) = ρ' g (U v))
include hU
end Transport
end GlobalTheory.StdMult
namespace GlobalTheory.StdMult
variable {n : ℕ} {ε : Fin n → Bool}
section Equivalent
variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V']
end Equivalent
section Chains
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {π : Matrix (Fin n) (Fin n) ℂ → (K →L[ℂ] K)}
end Chains
end GlobalTheory.StdMult
end


