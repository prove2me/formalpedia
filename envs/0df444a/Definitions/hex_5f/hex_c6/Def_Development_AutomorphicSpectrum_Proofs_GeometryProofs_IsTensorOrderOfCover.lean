-- Prove2me | Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:48:37.244938+00:00
-- url     : https://prove2.me/theorems/5fc6153d-96b0-5c40-8680-7f50c356bc98
-- title:
--   Is Tensor Order Of Cover
-- statement:
--   Definitions and structural lemmas for Is Tensor Order Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
def pullSec {A : Type} [CommRing A] {X : Scheme.{0}} (j : X ⟶ Spec (CommRingCat.of A)) (f : A) : Γ(X, ⊤) :=
  j.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom f)
section Omega
variable (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S}
  (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (N : ℕ)
end Omega
theorem translate_mem (Γ : QFGroup R T) (t : T) (f : T → R) (hf : f ∈ Γ.btOrder ⊤) :
    (fun h => f (t * h)) ∈ Γ.btOrder ⊤ := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine Algebra.subset_adjoin fun s y hy => ?_
    simpa [_root_.mul_assoc] using hg (t * s) y hy
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
def translate (Γ : QFGroup R T) (t : T) : Γ.btOrder ⊤ ≃ₐ[R] Γ.btOrder ⊤ where
  toFun f := ⟨fun h => f.1 (t * h), translate_mem Γ t f.1 f.2⟩
  invFun f := ⟨fun h => f.1 (t⁻¹ * h), translate_mem Γ t⁻¹ f.1 f.2⟩
  left_inv f := by ext h; simp
  right_inv f := by ext h; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq


