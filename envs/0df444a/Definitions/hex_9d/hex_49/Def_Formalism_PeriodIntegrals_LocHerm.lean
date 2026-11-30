-- Prove2me | Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
-- name    : Formalism_PeriodIntegrals_LocHerm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:19.570084+00:00
-- url     : https://prove2.me/theorems/9d49c55f-208a-51c1-91c7-495ba794be1e
-- title:
--   Loc Herm
-- statement:
--   Definitions and structural lemmas for Loc Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/LocHerm.lean

import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory ComplexConjugate ComplexOrder
open Formalism.MainNotions.S.Loc
namespace PI.LocHerm
def AllLoc (P : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E],
    Model F E → Prop) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK → P M
def LocWitt : Prop :=
  AllLoc fun {_F} _ _ _ {E} _ _ _ _ M => IsField E →
  ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V) (S₁ S₂ : Submodule E V)
    (σ : S₁ ≃ₗ[E] S₂), (∀ x y : S₁, H.h (σ x) (σ y) = H.h x y) →
    ∃ g : V ≃ₗ[E] V, (∀ x y, H.h (g x) (g y) = H.h x y) ∧ ∀ x : S₁, g x = σ x
def LocGlue : Prop :=
  AllLoc fun {_F} _ _ _ {E} _ _ _ _ M =>
  ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V) (abelian₂ : Submodule M.L.O V),
    H.IsSelfDual abelian₂ → ∀ (U : Submodule E V) (hU : IsCompl U (H.perp U)),
    (∀ u : V, u ∈ U → ((∃ x ∈ abelian₂, (Submodule.linearProjOfIsCompl U (H.perp U) hU x : V) = u) ↔
        ∀ y ∈ abelian₂, y ∈ U → H.h u y ∈ M.L.O)) ∧
    (∀ u : V, u ∈ H.perp U → ((∃ x ∈ abelian₂,
        (Submodule.linearProjOfIsCompl (H.perp U) U hU.symm x : V) = u) ↔
        ∀ y ∈ abelian₂, y ∈ H.perp U → H.h u y ∈ M.L.O))
def LocOProj : Prop :=
  AllLoc fun {_F} _ _ _ {E} _ _ _ _ M =>
  ∀ (W : Type) [AddCommGroup W] [Module E W] (P : Submodule M.L.O W), P.FG → Module.Projective M.L.O P
end PI.LocHerm


