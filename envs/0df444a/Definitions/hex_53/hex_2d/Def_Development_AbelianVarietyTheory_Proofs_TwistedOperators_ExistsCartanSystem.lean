-- Prove2me | Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCartanSystem
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCartanSystem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:20:36.79215+00:00
-- url     : https://prove2.me/theorems/532d5a5b-519f-515f-a2cf-d4fa20d30b74
-- title:
--   Exists Cartan System
-- statement:
--   Definitions and structural lemmas for Exists Cartan System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCartanSystem.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace GlobalTheory.CartanFinite
variable {n : ℕ}
def IsEigenbasis (s : Matrix (Fin n) (Fin n) ℂ) (g : GL (Fin n) ℂ) : Prop :=
  ∃ z : Fin n → ℂ, Function.Injective z ∧ s * g = g * diagonal z
variable {ε : Fin n → Bool}
end GlobalTheory.CartanFinite


