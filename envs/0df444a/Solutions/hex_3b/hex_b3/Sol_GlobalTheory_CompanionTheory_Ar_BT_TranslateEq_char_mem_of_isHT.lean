-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.char_mem_of_isHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:06:54.868571+00:00
-- url     : https://prove2.me/submissions/4e733c08-c18b-4f52-8a53-5688f44a6af7

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_8e.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_mul
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_BT_ValEmb_valAt_pull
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S}
  (i : Γ.G.left ⟶ G.left) {L : Type} [AddCommGroup L] [Module R L] (M : LieModel G x L) (N : ℕ)
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution (χ : T →* Rˣ) (w : Module.Dual R L) (h : Γ.IsHT i M N χ w) :
    (fun t => ((χ t : Rˣ) : R)) ∈ Γ.btOrder ⊤ := by
  obtain ⟨s, hs, -⟩ := h
  refine Algebra.subset_adjoin fun t g _ => ⟨⊤, trivial, pullSec Γ.G.hom ((χ t : Rˣ) : R) * s, fun u hu => ?_⟩
  have h1 : valAt (Γ.pt u).left ⊤ hu (pullSec Γ.G.hom ((χ t : Rˣ) : R)) =
      algebraMap R (FractionRing R) ((χ t : Rˣ) : R) :=
    ValEmb.valAt_pull Γ.G.hom (Γ.pt u).left _ (Over.w (Γ.pt u)) _
  rw [valAt_mul, h1, hs u, ← map_mul]
  simp
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
