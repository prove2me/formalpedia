-- Prove2me | Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNegOriginSmoothLocus
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNegOriginSmoothLocus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:29:21.035763+00:00
-- url     : https://prove2.me/theorems/8b9bec81-6d98-5f74-a947-57298401e29f
-- title:
--   Exists Neg Origin Smooth Locus
-- statement:
--   Definitions and structural lemmas for Exists Neg Origin Smooth Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsNegOriginSmoothLocus.lean

import Mathlib
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory
namespace WeierstrassCurve
namespace SmoothNeg
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
theorem equation_neg {A : Type*} [CommRing A] {V : WeierstrassCurve A} {P : Fin 3 → A}
    (h : V.toProjective.Equation P) : V.toProjective.Equation (V.toProjective.neg P) := by
  rw [WeierstrassCurve.Projective.equation_iff] at h ⊢
  simp only [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h
theorem span_le_span_neg {A : Type*} [CommRing A] (V : WeierstrassCurve A) (P : Fin 3 → A) :
    Ideal.span (Set.range P) ≤ Ideal.span (Set.range (V.toProjective.neg P)) := by
  have h0 : P 0 ∈ Ideal.span (Set.range (V.toProjective.neg P)) := Ideal.subset_span ⟨0, rfl⟩
  have h2 : P 2 ∈ Ideal.span (Set.range (V.toProjective.neg P)) := Ideal.subset_span ⟨2, rfl⟩
  have h1 : -P 1 - V.a₁ * P 0 - V.a₃ * P 2 ∈ Ideal.span (Set.range (V.toProjective.neg P)) :=
    Ideal.subset_span ⟨1, rfl⟩
  have h1' : P 1 ∈ Ideal.span (Set.range (V.toProjective.neg P)) := by
    have : P 1 = -((-P 1 - V.a₁ * P 0 - V.a₃ * P 2) + V.a₁ * P 0 + V.a₃ * P 2) := by ring
    rw [this]
    exact neg_mem (add_mem (add_mem h1 (Ideal.mul_mem_left _ _ h0)) (Ideal.mul_mem_left _ _ h2))
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> assumption
theorem isUnimodularSol_neg {A : Type*} [CommRing A] {V : WeierstrassCurve A} {P : Fin 3 → A}
    (h : IsUnimodularSol V P) : IsUnimodularSol V (V.toProjective.neg P) :=
  ⟨equation_neg h.equation, top_le_iff.mp (h.span_eq_top.ge.trans (span_le_span_neg V P))⟩
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
def negCoord : Fin 3 → HomRing W := (W.map (algebraMap R (HomRing W))).toProjective.neg (coord W)
theorem negCoord_mem (i : Fin 3) : negCoord W i ∈ grading W 1 := by
  fin_cases i
  · exact coord_mem W 0
  · change -coord W 1 - algebraMap R _ W.a₁ * coord W 0 - algebraMap R _ W.a₃ * coord W 2 ∈ _
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact sub_mem (sub_mem (neg_mem (coord_mem W 1)) (Submodule.smul_mem _ _ (coord_mem W 0)))
      (Submodule.smul_mem _ _ (coord_mem W 2))
  · exact coord_mem W 2
def negRingHom : HomRing W →+* HomRing W :=
  evalHom W (algebraMap R (HomRing W)) (negCoord W) (equation_neg (equation_coord W))
def negGraded : grading W →+*ᵍ grading W where
  toRingHom := negRingHom W
  map_mem := by
    rintro n _ ⟨p, hp, rfl⟩
    have hp' : p.IsHomogeneous n := hp
    change MvPolynomial.eval₂ (algebraMap R (HomRing W)) (negCoord W) p ∈ _
    rw [MvPolynomial.eval₂_eq]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have := SetLike.prod_pow_mem_graded (grading W) (fun _ => 1) (negCoord W) (F := d.support) d
      (fun i _ => negCoord_mem W i)
    rw [hp'.degree_eq_sum_deg_support hd]
    simpa using this
theorem irrelevant_le_map_negGraded :
    irrelevant (grading W) ≤ (irrelevant (grading W)).map (negGraded W) := by
  rw [← toIdeal_le_toIdeal_iff, irrelevant_eq_span_coord]
  refine (span_le_span_neg (W.map (algebraMap R (HomRing W))) (coord W)).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have : (W.map (algebraMap R (HomRing W))).toProjective.neg (coord W) i =
      negGraded W (coord W i) :=
    (evalHom_coord W (algebraMap R (HomRing W)) (negCoord W)
      (equation_neg (equation_coord W)) i).symm
  rw [this]
  exact Ideal.mem_map_of_mem (negGraded W) (mem_irrelevant_of_mem _ one_pos (coord_mem W i))
def negMap : scheme W ⟶ scheme W := Proj.map (negGraded W) (irrelevant_le_map_negGraded W)
end SmoothNeg
end WeierstrassCurve
end GlobalTheory


