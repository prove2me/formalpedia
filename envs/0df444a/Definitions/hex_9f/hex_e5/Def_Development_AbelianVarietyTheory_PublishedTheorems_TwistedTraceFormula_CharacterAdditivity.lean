-- Prove2me | Definitions.hex_9f.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CharacterAdditivity
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CharacterAdditivity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:45:46.333374+00:00
-- url     : https://prove2.me/theorems/9fe52c5f-f284-52b2-b849-1691c876df78
-- title:
--   Character Additivity
-- statement:
--   Definitions and structural lemmas for Character Additivity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/CharacterAdditivity.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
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
namespace GlobalTheory.Published
def CharacterAdditivity : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)) (hρ : IsAdmRep ε ρ) (r : ℕ) (Y : Fin (r + 1) → Submodule ℂ X)
    (H : Fin r → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (π : ∀ i, Matrix (Fin n) (Fin n) ℂ → (H i →L[ℂ] H i)) (hπ : ∀ i, IsIrrAdm ε (π i)),
    Y 0 = ⊥ → Y (Fin.last r) = kFinVec ε ρ → (∀ i, IsFactor ε ρ (Y i.castSucc) (Y i.succ) (π i)) →
    ∀ (μ : Measure (UJ ε)) [μ.IsHaarMeasure], ∀ f ∈ CcMat (ujMat ε),
      (∀ i, IsTraceClass (repOp (groupRep ε (hπ i).2.1.1) μ f)) ∧
      HasTrace (repOp (groupRep ε hρ.1) μ f) (∑ i, trace (repOp (groupRep ε (hπ i).2.1.1) μ f))
end GlobalTheory.Published
end


