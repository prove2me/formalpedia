-- Prove2me | Definitions.hex_c7.hex_05.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InducedInfinitesimalCharacter
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InducedInfinitesimalCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:28:21.06552+00:00
-- url     : https://prove2.me/theorems/c7058761-721b-5bb9-ab45-831ca34c3b06
-- title:
--   Induced Infinitesimal Character
-- statement:
--   Definitions and structural lemmas for Induced Infinitesimal Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/InducedInfinitesimalCharacter.lean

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
def InducedInfinitesimalCharacter : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε), ∃ χ : Fin n → ℂ, HasInfChar ε χ I.ρ
end GlobalTheory.Published
end


