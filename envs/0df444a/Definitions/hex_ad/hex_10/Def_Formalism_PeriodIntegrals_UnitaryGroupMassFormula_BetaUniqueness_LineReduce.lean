-- Prove2me | Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:55:16.522342+00:00
-- url     : https://prove2.me/theorems/ad102ddc-151a-4dad-8930-cf9332e618f2
-- title:
--   Line Reduce
-- statement:
--   Definitions and structural lemmas for Line Reduce, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.UnitaryGroupMassFormula.BetaLUniq
def LineReduce' : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E} (F : LFlag S r T) (F' F'' : LFlag S r T')
    (β₁ β₂ : S.V ≃ₗ[E] S.V) (k : ℕ), finrank E S.V = k + 2 * r + 1 →
    Submodule.IsLattice E Λ → IsLift Λ F' →
    (finrank E (UUE Λ F F') = 2 * r + 2 ∧ UUE Λ F F' ⊓ orth S (UUE Λ F F') = ⊥) →
    (∀ w ∈ orth S (Xplus F'), S.hT w w = 0 → w ∈ Xsp F') →
    β₁ ∈ Formalism.HermitianLatticesTheory.isom S.hT → β₂ ∈ Formalism.HermitianLatticesTheory.isom S.hT →
    (∀ j, (Xflag F' j).map (β₁ : S.V →ₗ[E] S.V) = Xflag F'' j) →
    (∀ j, (Xflag F' j).map (β₂ : S.V →ₗ[E] S.V) = Xflag F'' j) →
    β₁ F'.fl.z = F''.fl.z → β₂ F'.fl.z = F''.fl.z →
    (∀ x ∈ Hp Λ F F', β₂ x - β₁ x ∈ Xsp F'') →
    EigenOne Λ F F' β₁ β₂ →
      ∀ x ∈ orth S (Xsp F'), β₂ x - β₁ x ∈ Xsp F''
namespace LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end LR
section D7
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.UnitaryGroupMassFormula.BetaLUniq


