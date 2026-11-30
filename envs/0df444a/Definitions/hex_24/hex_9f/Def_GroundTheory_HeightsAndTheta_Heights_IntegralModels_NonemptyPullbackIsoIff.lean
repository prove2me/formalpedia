-- Prove2me | Definitions.hex_24.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_NonemptyPullbackIsoIff
-- name    : GroundTheory_HeightsAndTheta_Heights_IntegralModels_NonemptyPullbackIsoIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:49:51.719055+00:00
-- url     : https://prove2.me/theorems/249fe77d-8198-5c15-aac4-e730edc230cd
-- title:
--   Nonempty Pullback Iso Iff
-- statement:
--   Definitions and structural lemmas for Nonempty Pullback Iso Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/NonemptyPullbackIsoIff.lean

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace
noncomputable section
universe u
def SpreadBundle.Along (X : Scheme.{0}) (p : Nat.Primes)
    (g : Spec (.of (ZLoc p)) ⟶ Spec (.of ℤ)) : Prop :=
  ∀ E : (pullback (toSpecZ X) g).Modules, IsVectorBundle E →
    ∃ m : ℕ, 0 < m ∧ ¬ (p : ℕ) ∣ m ∧ ∀ m' : ℕ, m ∣ m' → ¬ (p : ℕ) ∣ m' →
      ∃ E' : (invOpen X m').toScheme.Modules, IsVectorBundle E' ∧
        Nonempty ((Scheme.Modules.pullback (pullback.fst (toSpecZ X) g ∣_ invOpen X m')).obj E' ≅
          (Scheme.Modules.pullback (pullback.fst (toSpecZ X) g ⁻¹ᵁ invOpen X m').ι).obj E)
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model


