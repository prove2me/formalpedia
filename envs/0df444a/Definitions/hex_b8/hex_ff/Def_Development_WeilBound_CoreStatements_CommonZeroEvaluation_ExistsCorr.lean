-- Prove2me | Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:23.439624+00:00
-- url     : https://prove2.me/theorems/b8ff13eb-f6d3-4eaa-8892-0b1a48187087
-- title:
--   Exists Corr
-- statement:
--   Definitions and structural lemmas for Exists Corr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
abbrev sc {S : Scheme.{0}} (x : Spec (CommRingCat.of R) ⟶ S) (c : R) : epsAt x ⟶ epsAt x :=
  LieEx.hom x (c • (LinearMap.id : R →ₗ[R] R))
structure Corr {S₁ S₂ : Scheme.{0}} (G₁ : Over S₁) (G₂ : Over S₂) [GrpObj G₁] [GrpObj G₂] {O : Type}
    (a₁ : O → (G₁ ⟶ G₁)) (a₂ : O → (G₂ ⟶ G₂)) (x₁ : Spec (CommRingCat.of R) ⟶ S₁)
    (x₂ : Spec (CommRingCat.of R) ⟶ S₂) where

  e : (epsAt x₁ ⟶ G₁) ≃* (epsAt x₂ ⟶ G₂)
  tan : ∀ v, IsTanAt G₂ x₂ (e v) ↔ IsTanAt G₁ x₁ v
  act : ∀ a v, e (v ≫ a₁ a) = e v ≫ a₂ a
  scale : ∀ c v, e (sc x₁ c ≫ v) = sc x₂ c ≫ e v
section Corr
variable {S₁ S₂ S₃ : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G₃ : Over S₃} [GrpObj G₁] [GrpObj G₂] [GrpObj G₃]
  {O : Type} {a₁ : O → (G₁ ⟶ G₁)} {a₂ : O → (G₂ ⟶ G₂)} {a₃ : O → (G₃ ⟶ G₃)}
  {x₁ : Spec (CommRingCat.of R) ⟶ S₁} {x₂ : Spec (CommRingCat.of R) ⟶ S₂} {x₃ : Spec (CommRingCat.of R) ⟶ S₃}
def Corr.symm (C : Corr G₁ G₂ a₁ a₂ x₁ x₂) : Corr G₂ G₁ a₂ a₁ x₂ x₁ where
  e := C.e.symm
  tan v := by rw [← C.tan, MulEquiv.apply_symm_apply]
  act a v := C.e.injective (by rw [C.act, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
  scale c v := C.e.injective (by rw [C.scale, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
def Corr.trans (C : Corr G₁ G₂ a₁ a₂ x₁ x₂) (D : Corr G₂ G₃ a₂ a₃ x₂ x₃) : Corr G₁ G₃ a₁ a₃ x₁ x₃ where
  e := C.e.trans D.e
  tan v := (D.tan _).trans (C.tan v)
  act a v := by rw [MulEquiv.trans_apply, MulEquiv.trans_apply, C.act, D.act]
  scale c v := by rw [MulEquiv.trans_apply, MulEquiv.trans_apply, C.scale, D.scale]
variable {f : S₁ ⟶ S₂} {φ : G₁.left ⟶ G₂.left}
end Corr
section Span
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]
variable [IsCommMonObj G] [Algebra R F]
end Span
end ModelDimension.Tan


