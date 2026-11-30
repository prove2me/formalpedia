-- Prove2me | Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:31.210131+00:00
-- url     : https://prove2.me/theorems/a14a1845-7bea-52df-9406-9a0523ed3cb7
-- title:
--   Loc Glue Of Pair
-- statement:
--   Definitions and structural lemmas for Loc Glue Of Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/LocGlueOfPair.lean

import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
namespace PI.LocHerm.Glue
def Riesz : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E) (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V) (f : V →ₗ[E] E),
    ∃ x : V, ∀ v, H.h v x = f v
def Scale : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK → ∀ (V : Type) [AddCommGroup V] [Module E V] (S : Submodule M.L.O V)
    (w : V), w ∈ Submodule.span E (S : Set V) →
    ∃ r : 𝒪[F], (r : F) ≠ 0 ∧ algebraMap F E r • w ∈ S
def Pair : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK → ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V)
    (abelian₂ : Submodule M.L.O V), H.IsSelfDual abelian₂ → ∀ (A B : Submodule E V) (hAB : IsCompl A B),
    (∀ a ∈ A, ∀ b ∈ B, H.h a b = 0 ∧ H.h b a = 0) →
    ∀ u : V, u ∈ A → ((∃ x ∈ abelian₂, (Submodule.linearProjOfIsCompl A B hAB x : V) = u) ↔
        ∀ y ∈ abelian₂, y ∈ A → H.h u y ∈ M.L.O)
end PI.LocHerm.Glue


