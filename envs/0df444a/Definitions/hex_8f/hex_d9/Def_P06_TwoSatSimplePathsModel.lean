-- Prove2me | Definitions.hex_8f.hex_d9.Def_P06_TwoSatSimplePathsModel
-- name    : P06_TwoSatSimplePathsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:51:17.20979+00:00
-- url     : https://prove2.me/theorems/8fd99b11-d4d5-5572-adca-2362634436b3
-- title:
--   Indexed simple implication paths in two-CNF
-- statement:
--   Bridges list-indexed two-CNF formulas with the arithmetic-circuit model and states actual clause-realized, simple, bounded contradictory implication paths.
-- source:
--   Convert the published two-SAT failure walks into actual clause-occurrence indexed walks, erase loops while preserving endpoints, and apply the published clause-path realization theorem.

import Definitions.hex_51.hex_dd.Def_P06_ClausePathRealizationModel
import Definitions.hex_44.hex_93.Def_P06_TwoSatPathFirstFailureIPSClaim

noncomputable section
open BalancedImplicationsLinearMass

namespace TwoSatIndexedBridge

def indexedFormula {n : ℕ} (F : TwoSatImplicationPaths.Formula n) : CNF n F.length :=
  fun j => F.get j

end TwoSatIndexedBridge

namespace P06TwoSatSimplePaths

def Statement : Prop :=
  ∀ {n : ℕ} (F : TwoSatImplicationPaths.Formula n),
    (∀ c ∈ F, c.card ≤ 2) → (∀ c ∈ F, c.Nonempty) →
    (¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) →
    ∃ v : Fin n, ∃ L₁ L₂ : ℕ,
      ∃ p : ImplicationPath n F.length L₁, ∃ q : ImplicationPath n F.length L₂,
        p.formula = TwoSatIndexedBridge.indexedFormula F ∧
        q.formula = TwoSatIndexedBridge.indexedFormula F ∧
        0 < L₁ ∧ 0 < L₂ ∧
        p.vertex 0 = (v, true) ∧ p.vertex (Fin.last L₁) = (v, false) ∧
        q.vertex 0 = (v, false) ∧ q.vertex (Fin.last L₂) = (v, true) ∧
        Function.Injective p.vertex ∧ Function.Injective q.vertex ∧
        L₁ < 2 * n ∧ L₂ < 2 * n

end P06TwoSatSimplePaths


