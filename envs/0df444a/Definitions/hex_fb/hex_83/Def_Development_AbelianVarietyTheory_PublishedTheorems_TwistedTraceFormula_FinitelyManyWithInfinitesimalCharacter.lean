-- Prove2me | Definitions.hex_fb.hex_83.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FinitelyManyWithInfinitesimalCharacter
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FinitelyManyWithInfinitesimalCharacter
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:06.897904+00:00
-- url     : https://prove2.me/theorems/fb8360d5-0ade-55ee-bcd8-eb31c6e2efdb
-- title:
--   Finitely Many With Infinitesimal Character
-- statement:
--   Definitions and structural lemmas for Finitely Many With Infinitesimal Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FinitelyManyWithInfinitesimalCharacter.lean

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
def FinitelyManyWithInfinitesimalCharacter : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (χ : Fin n → ℂ), ∃ N : ℕ,
    ∀ (H : Fin (N + 1) → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
      [∀ i, CompleteSpace (H i)] (π : ∀ i, Matrix (Fin n) (Fin n) ℂ → (H i →L[ℂ] H i)),
      (∀ i, IsIrrAdm ε (π i) ∧ HasInfChar ε χ (π i)) →
      ∃ i l, i ≠ l ∧ IsFactor ε (π i) ⊥ (kFinVec ε (π i)) (π l)
end GlobalTheory.Published
end


