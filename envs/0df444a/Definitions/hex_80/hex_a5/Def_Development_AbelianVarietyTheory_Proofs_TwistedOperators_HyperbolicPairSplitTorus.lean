-- Prove2me | Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:01:18.262211+00:00
-- url     : https://prove2.me/theorems/80a51e63-8de0-5b9e-9dbd-cdbd73667714
-- title:
--   Hyperbolic Pair Split Torus
-- statement:
--   Definitions and structural lemmas for Hyperbolic Pair Split Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} (ε : Fin n → Bool)
def bJ (u y : Fin n → ℂ) : ℂ := star u ⬝ᵥ (Jm ε *ᵥ y)
variable {ε}
end GlobalTheory.SplitTorus
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.SplitTorus
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.SplitTorus
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.SplitTorus
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
section
variable {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
include hP hpq hG
end
end GlobalTheory.SplitTorus
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
section
variable {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
include hP hpq hG
end
end GlobalTheory.SplitTorus
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.SplitTorus
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)


