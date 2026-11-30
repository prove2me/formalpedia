-- Prove2me | Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:03:36.93143+00:00
-- url     : https://prove2.me/theorems/7c598b42-2c98-5c3b-9c74-26b9f9bc8507
-- title:
--   Spec Map Comp App LE
-- statement:
--   Definitions and structural lemmas for Spec Map Comp App LE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SpecMapCompAppLE.lean

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.InvDer
def ev {C : Type} [CommRing C] {X : Scheme.{0}} (y : Sp C ⟶ X) (V : X.Opens) (h : ⊤ ≤ y ⁻¹ᵁ V) : Γ(X, V) →+* C :=
  (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.comp (y.appLE V ⊤ h).hom
def bmap {R C : Type} [CommRing R] [CommRing C] (b : Sp C ⟶ Sp R) : R →+* C := (Spec.preimage b).hom
theorem spMap_bmap {R C : Type} [CommRing R] [CommRing C] (b : Sp C ⟶ Sp R) : spMap (bmap b) = b := by
  simp [spMap, bmap]
theorem dualMap_sq {R C : Type} [CommRing R] [CommRing C] (β : R →+* C) :
    spMap (dualMap β) ≫ spMap (algebraMap R (DualNumber R)) = spMap (algebraMap C (DualNumber C)) ≫ spMap β := by
  simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun r => ?_
  ext <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
theorem dualMap_fst_sq {R C : Type} [CommRing R] [CommRing C] (β : R →+* C) :
    spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ spMap (dualMap β) =
      spMap β ≫ spMap (TrivSqZeroExt.fstHom R R R).toRingHom := by
  simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun r => ?_
  simp [dualMap]
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
def piE {C : Type} [CommRing C] (b : Sp C ⟶ Sp R) : epsAt b ⟶ Over.mk b :=
  Over.homMk (spMap (algebraMap C (DualNumber C))) rfl
def rhoE {C : Type} [CommRing C] (b : Sp C ⟶ Sp R) : epsAt b ⟶ epsAt (𝟙 (Sp R)) :=
  Over.homMk (spMap (dualMap (bmap b))) (by
    show spMap _ ≫ spMap (algebraMap R _) ≫ 𝟙 _ = spMap _ ≫ b
    rw [Category.comp_id, dualMap_sq, spMap_bmap])
def tr (v : epsAt (𝟙 (Sp R)) ⟶ G) {C : Type} [CommRing C] (y : Sp C ⟶ G.left) : Sp (DualNumber C) ⟶ G.left :=
  ((piE (y ≫ G.hom) ≫ (Over.homMk y rfl : Over.mk (y ≫ G.hom) ⟶ G)) * (rhoE (y ≫ G.hom) ≫ v)).left
theorem tr_fst (v : epsAt (𝟙 (Sp R)) ⟶ G) (hv : IsTanAt G (𝟙 (Sp R)) v) {C : Type} [CommRing C] (y : Sp C ⟶ G.left) :
    spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ tr v y = y := by
  let δ : Over.mk (y ≫ G.hom) ⟶ epsAt (y ≫ G.hom) :=
    Over.homMk (spMap (TrivSqZeroExt.fstHom C C C).toRingHom) (by
      show spMap _ ≫ spMap (algebraMap C _) ≫ y ≫ G.hom = y ≫ G.hom
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : (TrivSqZeroExt.fstHom C C C).toRingHom.comp (algebraMap C (DualNumber C)) = RingHom.id C := by
        refine RingHom.ext fun r => ?_
        simp [TrivSqZeroExt.algebraMap_eq_inl]
      rw [show ((algebraMap C (DualNumber C) : C →+* DualNumber C)) = algebraMap C (DualNumber C) from rfl]
      erw [this]
      simp)
  have h1 : δ ≫ piE (y ≫ G.hom) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    show spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ spMap (algebraMap C _) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (TrivSqZeroExt.fstHom C C C).toRingHom.comp (algebraMap C (DualNumber C)) = RingHom.id C := by
      refine RingHom.ext fun r => ?_
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    erw [this]
    simp
  have h2 : δ ≫ rhoE (y ≫ G.hom) ≫ v = 1 := by
    let τ : Over.mk (y ≫ G.hom) ⟶ Over.mk (𝟙 (Sp R)) := Over.homMk (y ≫ G.hom) (by simp)
    have : δ ≫ rhoE (y ≫ G.hom) ≫ v = τ ≫ (1 : Over.mk (𝟙 (Sp R)) ⟶ G) := by
      apply Over.OverMorphism.ext
      show spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ spMap (dualMap (bmap (y ≫ G.hom))) ≫ v.left =
        (y ≫ G.hom) ≫ (1 : Over.mk (𝟙 (Sp R)) ⟶ G).left
      rw [← Category.assoc, dualMap_fst_sq, Category.assoc, hv, spMap_bmap]
    rw [this, MonObj.comp_one]
  have h3 : δ ≫ ((piE (y ≫ G.hom) ≫ (Over.homMk y rfl : Over.mk (y ≫ G.hom) ⟶ G)) * (rhoE (y ≫ G.hom) ≫ v)) =
      Over.homMk y rfl := by
    rw [MonObj.comp_mul, h2, ← Category.assoc, h1, Category.id_comp, _root_.mul_one]
  exact congrArg (fun m => m.left) h3
theorem surj_fst {C : Type} [CommRing C] (q : Sp (DualNumber C)) :
    ∃ p : Sp C, spMap (TrivSqZeroExt.fstHom C C C).toRingHom p = q := by
  refine ⟨PrimeSpectrum.comap (algebraMap C (DualNumber C)) q, ?_⟩
  show PrimeSpectrum.comap (TrivSqZeroExt.fstHom C C C).toRingHom (PrimeSpectrum.comap (algebraMap C (DualNumber C)) q) = q
  apply PrimeSpectrum.ext
  ext x
  have hn : TrivSqZeroExt.inr x.snd ∈ q.asIdeal := by
    have h2 : (TrivSqZeroExt.inr x.snd : DualNumber C) * TrivSqZeroExt.inr x.snd = 0 := by simp
    have : (TrivSqZeroExt.inr x.snd : DualNumber C) * TrivSqZeroExt.inr x.snd ∈ q.asIdeal := by
      rw [h2]; exact zero_mem _
    exact (q.isPrime.mem_or_mem this).elim id id
  have hx : x = algebraMap C (DualNumber C) x.fst + TrivSqZeroExt.inr x.snd := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  show algebraMap C (DualNumber C) x.fst ∈ q.asIdeal ↔ x ∈ q.asIdeal
  constructor
  · intro h; rw [hx]; exact add_mem h hn
  · intro h
    have : algebraMap C (DualNumber C) x.fst = x - TrivSqZeroExt.inr x.snd := eq_sub_of_add_eq hx.symm
    rw [this]; exact sub_mem h hn
theorem tr_top (v : epsAt (𝟙 (Sp R)) ⟶ G) (hv : IsTanAt G (𝟙 (Sp R)) v) {C : Type} [CommRing C] (y : Sp C ⟶ G.left)
    (V : G.left.Opens) (h : ⊤ ≤ y ⁻¹ᵁ V) : ⊤ ≤ (tr v y) ⁻¹ᵁ V := by
  intro q _
  obtain ⟨p, rfl⟩ := surj_fst q
  have : (spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ tr v y) p ∈ V := by
    rw [tr_fst v hv]; exact h (show p ∈ (⊤ : (Sp C).Opens) from trivial)
  exact this
section Aff
variable {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V)
include hV in
theorem from_top : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V := by rw [hV.fromSpec_preimage_self]
end Aff
section Der
variable (v : epsAt (𝟙 (Sp R)) ⟶ G) (hv : IsTanAt G (𝟙 (Sp R)) v) {V : G.left.Opens} (hV : IsAffineOpen V)
def trV : Γ(G.left, V) →+* DualNumber Γ(G.left, V) :=
  ev (tr v (C := Γ(G.left, V)) hV.fromSpec) V (tr_top v hv _ V (from_top hV))
def der : Γ(G.left, V) →+ Γ(G.left, V) where
  toFun g := (trV v hv hV g).snd
  map_zero' := by simp
  map_add' a b := by simp
end Der
end GlobalTheory.CompanionTheory.Ar.InvDer


