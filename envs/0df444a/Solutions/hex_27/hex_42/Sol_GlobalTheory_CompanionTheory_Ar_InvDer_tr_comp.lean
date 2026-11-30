-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.tr_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:35.092402+00:00
-- url     : https://prove2.me/submissions/23413401-97bc-415a-bf47-30a8bea6bd55

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Theorems.hex_de.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_bmap_spMap
import Theorems.hex_05.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_dualMap_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.InvDer
theorem _root_.solution (v : epsAt (𝟙 (Sp R)) ⟶ G) {C C' : Type} [CommRing C] [CommRing C'] (ψ : C →+* C') (y : Sp C ⟶ G.left) :
    tr v (spMap ψ ≫ y) = spMap (dualMap ψ) ≫ tr v y := by
  have hb : bmap ((spMap ψ ≫ y) ≫ G.hom) = ψ.comp (bmap (y ≫ G.hom)) := by
    have : (spMap ψ ≫ y) ≫ G.hom = spMap (ψ.comp (bmap (y ≫ G.hom))) := by
      rw [Category.assoc]
      conv_lhs => rw [← spMap_bmap (y ≫ G.hom)]
      simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [this, bmap_spMap]
  let Ψ : epsAt ((spMap ψ ≫ y) ≫ G.hom) ⟶ epsAt (y ≫ G.hom) :=
    Over.homMk (spMap (dualMap ψ)) (by
      show spMap (dualMap ψ) ≫ spMap (algebraMap C _) ≫ y ≫ G.hom = spMap (algebraMap C' _) ≫ (spMap ψ ≫ y) ≫ G.hom
      rw [← Category.assoc, dualMap_sq]
      simp only [Category.assoc])
  have h1 : piE ((spMap ψ ≫ y) ≫ G.hom) ≫ (Over.homMk (spMap ψ ≫ y) rfl : Over.mk ((spMap ψ ≫ y) ≫ G.hom) ⟶ G) =
      Ψ ≫ piE (y ≫ G.hom) ≫ (Over.homMk y rfl : Over.mk (y ≫ G.hom) ⟶ G) := by
    apply Over.OverMorphism.ext
    show spMap (algebraMap C' _) ≫ spMap ψ ≫ y = spMap (dualMap ψ) ≫ spMap (algebraMap C _) ≫ y
    rw [← Category.assoc, ← Category.assoc, dualMap_sq]
  have h2 : rhoE ((spMap ψ ≫ y) ≫ G.hom) = Ψ ≫ rhoE (y ≫ G.hom) := by
    apply Over.OverMorphism.ext
    show spMap (dualMap (bmap ((spMap ψ ≫ y) ≫ G.hom))) = spMap (dualMap ψ) ≫ spMap (dualMap (bmap (y ≫ G.hom)))
    rw [hb, dualMap_comp]
    simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h2' : rhoE ((spMap ψ ≫ y) ≫ G.hom) ≫ v = Ψ ≫ rhoE (y ≫ G.hom) ≫ v := by
    rw [h2]; exact Category.assoc _ _ _
  unfold tr
  rw [h1, h2', ← MonObj.comp_mul]
  rfl
end GlobalTheory.CompanionTheory.Ar.InvDer
