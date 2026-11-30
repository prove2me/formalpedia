-- Prove2me | Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:00:55.505048+00:00
-- url     : https://prove2.me/theorems/67a55d0c-fc50-5ffb-ac6c-e4754a26bfb4
-- title:
--   Is Scalar Refl
-- statement:
--   Definitions and structural lemmas for Is Scalar Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean

import Mathlib
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
structure DC (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (y y' : LFlag S r T')
    (n m : S.V ≃ₗ[E] S.V) : Prop where
  hF : IsLift Λ F
  hy : IsLift Λ y
  hn : n ∈ NLam Λ F
  hm : m ∈ NLam Λ y
  hfr : ∀ a, frame y' a = n (m (frame y a))
  hzt : y'.zt = n (m y.zt)
section Move
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {y y' : LFlag S r T'}
  {n m : S.V ≃ₗ[E] S.V}
end Move
end PI.UnitaryGroupMassFormula.ScalRelRepFree


