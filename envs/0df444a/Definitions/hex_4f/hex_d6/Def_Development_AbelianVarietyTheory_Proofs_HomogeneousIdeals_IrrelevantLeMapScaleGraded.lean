-- Prove2me | Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
-- name    : Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:08:20.356433+00:00
-- url     : https://prove2.me/theorems/4fd6c3a6-34fb-41fa-ad76-bd43a6d6cc8a
-- title:
--   Irrelevant Le Map Scale Graded
-- statement:
--   Definitions and structural lemmas for Irrelevant Le Map Scale Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrrelevantLeMapScaleGraded.lean

import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_46.hex_60.Thm_GlobalTheory_WeightScale_isUnimodularSol_triple
import Theorems.hex_08.hex_89.Thm_GlobalTheory_ProjPoint_ofHom_map
import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_63.hex_31.Thm_GlobalTheory_WeightScale_curve_map_eq
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_WeightScale_equation_triple
import Theorems.hex_91.hex_bf.Thm_GlobalTheory_WeightScale_span_le_span_triple
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
noncomputable section
namespace GlobalTheory.WeightScale
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {u : R} (hu : IsUnit u)
  (hW : curve u W = W)
def scaledCoord (u : R) : Fin 3 → HomRing W := triple (algebraMap R _ u) (coord W)
theorem scaledCoord_mem (u : R) (i : Fin 3) : scaledCoord W u i ∈ grading W 1 := by
  fin_cases i
  · change algebraMap R _ u ^ 2 * coord W 0 ∈ _
    rw [← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (coord_mem W 0)
  · change algebraMap R _ u ^ 3 * coord W 1 ∈ _
    rw [← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (coord_mem W 1)
  · exact coord_mem W 2
include hW in
theorem equation_scaledCoord :
    (W.map (algebraMap R (HomRing W))).toProjective.Equation (scaledCoord W u) := by
  have := equation_triple (algebraMap R (HomRing W) u) (V := W.map (algebraMap R (HomRing W)))
    (equation_coord W)
  rwa [curve_map_eq _ hW] at this
def scaleGraded : grading W →+*ᵍ grading W where
  toRingHom := evalHom W (algebraMap R (HomRing W)) (scaledCoord W u) (equation_scaledCoord W hW)
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    have hp' : p.IsHomogeneous n := hp
    change MvPolynomial.eval₂ (algebraMap R (HomRing W)) (scaledCoord W u) p ∈ _
    rw [MvPolynomial.eval₂_eq]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have := SetLike.prod_pow_mem_graded (grading W) (fun _ => 1) (scaledCoord W u)
      (F := d.support) d (fun i _ => scaledCoord_mem W u i)
    rw [hp'.degree_eq_sum_deg_support hd]
    simpa using this
include hu in
theorem irrelevant_le_map_scaleGraded :
    irrelevant (grading W) ≤ (irrelevant (grading W)).map (scaleGraded W hW) := by
  rw [← toIdeal_le_toIdeal_iff, irrelevant_eq_span_coord]
  refine (span_le_span_triple (hu.map (algebraMap R (HomRing W))) (coord W)).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have : triple (algebraMap R (HomRing W) u) (coord W) i = scaleGraded W hW (coord W i) :=
    (evalHom_coord W (algebraMap R (HomRing W)) (scaledCoord W u)
      (equation_scaledCoord W hW) i).symm
  rw [this]
  exact Ideal.mem_map_of_mem (scaleGraded W hW) (mem_irrelevant_of_mem _ one_pos (coord_mem W i))
def scaleMap : scheme W ⟶ scheme W :=
  Proj.map (scaleGraded W hW) (irrelevant_le_map_scaleGraded W hu hW)
private theorem p2mCheckedScaleMap {A : Type} [CommRing A] (ρ : R →+* A) (P : Fin 3 → A)
    (hP : IsUnimodularSol (W.map ρ) P) :
    ptHom W ρ P hP ≫ scaleMap W hu hW = ptHom W ρ (triple (ρ u) P)
      (isUnimodularSol_triple (hu.map ρ) (curve_map_eq ρ hW) hP) := by
  refine (ProjPoint.ofHom_map (scaleGraded W hW) (irrelevant_le_map_scaleGraded W hu hW) _
    (map_irrelevant_evalHom W hP)).trans ?_
  have : (evalHom W ρ P hP.equation).comp (scaleGraded W hW).toRingHom =
      evalHom W ρ _ (isUnimodularSol_triple (hu.map ρ) (curve_map_eq ρ hW) hP).equation := by
    refine homRing_hom_ext W (fun r => ?_) (fun i => ?_)
    · refine (congrArg (evalHom W ρ P hP.equation) (evalHom_algebraMap W _ (scaledCoord W u)
        (equation_scaledCoord W hW) r)).trans ?_
      rw [evalHom_algebraMap, evalHom_algebraMap]
    refine (congrArg (evalHom W ρ P hP.equation) (evalHom_coord W _ (scaledCoord W u)
      (equation_scaledCoord W hW) i)).trans ?_
    rw [evalHom_coord]
    fin_cases i <;> simp [scaledCoord, triple]
  simp only [this]
  rfl
#print axioms p2mCheckedScaleMap
theorem scaleMap_toSpec : scaleMap W hu hW ≫ toSpec W = toSpec W := by
  apply scheme_hom_ext
  · rw [chartY, pt_eq_ptHom, (reassoc_of% @p2mCheckedScaleMap), ptHom_toSpec, ptHom_toSpec]
  · rw [chartZ, pt_eq_ptHom, (reassoc_of% @p2mCheckedScaleMap), ptHom_toSpec, ptHom_toSpec]
def scaleOver : schemeOver W ⟶ schemeOver W :=
  Over.homMk (scaleMap W hu hW) (scaleMap_toSpec W hu hW)
omit hu hW in

def AddsByLaws (m : schemeOver W ⊗ schemeOver W ⟶ schemeOver W) : Prop :=
  ∀ (A : Type) [CommRing A] (ρ : R →+* A) (P Q T : Fin 3 → A)
    (hP : IsUnimodularSol (W.map ρ) P) (hQ : IsUnimodularSol (W.map ρ) Q)
    (hT : IsUnimodularSol (W.map ρ) T),
    (Proportional T ((W.map ρ).toProjective.addXYZ P Q) ∧
      Proportional T (diagXYZ (W.map ρ).toProjective P Q)) →
    ∀ x y : Over.mk (spMap ρ) ⟶ schemeOver W, x.left = ptHom W ρ P hP →
      y.left = ptHom W ρ Q hQ → (lift x y ≫ m).left = ptHom W ρ T hT
end GlobalTheory.WeightScale


