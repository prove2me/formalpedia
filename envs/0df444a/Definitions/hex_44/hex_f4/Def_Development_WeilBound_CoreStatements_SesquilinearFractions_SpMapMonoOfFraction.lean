-- Prove2me | Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:51.302606+00:00
-- url     : https://prove2.me/theorems/44f46619-fef8-4097-81ac-a5b9e07c10c2
-- title:
--   Sp Map Mono Of Fraction
-- statement:
--   Definitions and structural lemmas for Sp Map Mono Of Fraction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/SpMapMonoOfFraction.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace PositivityTheory.Xgf.BaseChangeTangents
section Comb
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {R : Type} [CommRing R] {x : Sp R ⟶ S}
end Comb
section BC
variable {V K : Type} [CommRing V] [CommRing K] (VK : V →+* K) {G : Over (Sp V)} [GrpObj G] {G' : Over (Sp K)}
  [GrpObj G'] {φ' : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap VK) φ')
theorem bc_cond_lemma :
    spMap (dualMap VK) ≫ (epsAt (𝟙 (Sp V))).hom = (epsAt (𝟙 (Sp K))).hom ≫ spMap VK := by
  simp only [epsAt, Over.mk_hom, Category.comp_id, spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun a => TrivSqZeroExt.ext ?_ ?_
  · simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
  · simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
theorem bc_cond (w : epsAt (𝟙 (Sp V)) ⟶ G) :
    (spMap (dualMap VK) ≫ w.left) ≫ G.hom = (epsAt (𝟙 (Sp K))).hom ≫ spMap VK := by
  rw [Category.assoc, Over.w]
  exact bc_cond_lemma VK
def bcTan (w : epsAt (𝟙 (Sp V)) ⟶ G) : epsAt (𝟙 (Sp K)) ⟶ G' :=
  Over.homMk (h.1.lift (spMap (dualMap VK) ≫ w.left) (epsAt (𝟙 (Sp K))).hom (bc_cond VK w)) (h.1.lift_snd _ _ _)
theorem bcTan_left (w : epsAt (𝟙 (Sp V)) ⟶ G) : (bcTan VK h w).left ≫ φ' = spMap (dualMap VK) ≫ w.left :=
  h.1.lift_fst _ _ _
theorem bcTan_unique (w : epsAt (𝟙 (Sp V)) ⟶ G) (s : epsAt (𝟙 (Sp K)) ⟶ G')
    (hs : s.left ≫ φ' = spMap (dualMap VK) ≫ w.left) : s = bcTan VK h w := by
  apply Over.OverMorphism.ext
  apply h.1.hom_ext
  · rw [hs, bcTan_left]
  · rw [Over.w s, Over.w (bcTan VK h w)]
theorem bcTan_mul (w w' : epsAt (𝟙 (Sp V)) ⟶ G) :
    bcTan VK h (w * w') = bcTan VK h w * bcTan VK h w' := by
  symm
  apply bcTan_unique
  let g : Over.mk ((epsAt (𝟙 (Sp K))).hom ≫ spMap VK) ⟶ epsAt (𝟙 (Sp V)) :=
    Over.homMk (spMap (dualMap VK)) (bc_cond_lemma VK)
  have := h.2 (epsAt (𝟙 (Sp K))) (bcTan VK h w) (bcTan VK h w') (g ≫ w) (g ≫ w')
    (bcTan_left VK h w).symm (bcTan_left VK h w').symm
  rw [← this, ← MonObj.comp_mul]
  rfl
theorem bcTan_one : bcTan VK h (1 : epsAt (𝟙 (Sp V)) ⟶ G) = 1 := by
  have := bcTan_mul VK h 1 1
  rw [_root_.mul_one] at this
  exact mul_eq_left.1 this.symm
def bcHom : (epsAt (𝟙 (Sp V)) ⟶ G) →* (epsAt (𝟙 (Sp K)) ⟶ G') where
  toFun := bcTan VK h
  map_one' := bcTan_one VK h
  map_mul' := bcTan_mul VK h
end BC
section Push
variable {S : Scheme.{0}} {K : Type} [CommRing K] {G : Over S} [GrpObj G] {G' : Over (Sp K)} [GrpObj G']
  {y₀ : Sp K ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G y₀ φ)
include hp
theorem push_cond (s : epsAt (𝟙 (Sp K)) ⟶ G') : (s.left ≫ φ) ≫ G.hom = (epsAt y₀).hom := by
  rw [Category.assoc, hp.1.w, ← Category.assoc, Over.w s]
  show (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ 𝟙 _) ≫ y₀ = _
  rw [Category.comp_id]
  rfl
def push (s : epsAt (𝟙 (Sp K)) ⟶ G') : epsAt y₀ ⟶ G := Over.homMk (s.left ≫ φ) (push_cond hp s)
theorem push_left (s : epsAt (𝟙 (Sp K)) ⟶ G') : (push hp s).left = s.left ≫ φ := rfl
theorem push_mul (s s' : epsAt (𝟙 (Sp K)) ⟶ G') : push hp (s * s') = push hp s * push hp s' := by
  let g : Over.mk ((epsAt (𝟙 (Sp K))).hom ≫ y₀) ⟶ epsAt y₀ := Over.homMk (𝟙 _) (by simp [epsAt])
  have := hp.2 (epsAt (𝟙 (Sp K))) s s' (g ≫ push hp s) (g ≫ push hp s') (by simp [g, push_left])
    (by simp [g, push_left])
  rw [← MonObj.comp_mul] at this
  apply Over.OverMorphism.ext
  rw [push_left, ← this]
  simp [g]
def pushHom : (epsAt (𝟙 (Sp K)) ⟶ G') →* (epsAt y₀ ⟶ G) where
  toFun := push hp
  map_one' := by
    have := push_mul hp 1 1
    rw [_root_.mul_one] at this
    exact mul_eq_left.1 this.symm
  map_mul' := push_mul hp
end Push
end PositivityTheory.Xgf.BaseChangeTangents


