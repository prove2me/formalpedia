-- Prove2me | Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:02:20.187263+00:00
-- url     : https://prove2.me/theorems/7a1e2b4d-e4aa-5cb1-a436-6a4dc8f2d127
-- title:
--   Sub Chain Subspace Bridge
-- statement:
--   Definitions and structural lemmas for Sub Chain Subspace Bridge, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubChainSubspaceBridge.lean

import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_ef.hex_f3.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_barycentricSubdivSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_3f.hex_20.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_boundary_apply
import Theorems.hex_7a.hex_79.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_generator
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_62.hex_66.Thm_SphereOddDegree_SphereOrientationPos_degree_id
import Theorems.hex_af.hex_20.Thm_SphereOddDegree_SphereOrientation_degree_id
import Theorems.hex_47.hex_47.Thm_SphereOddDegree_SphereSuspensionTower_isoSucc_zero
import Theorems.hex_ff.hex_2a.Thm_SphereOddDegree_SphereSuspensionTower_orientation_iso
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_fa.hex_1d.Thm_SphereOddDegree_degreeOfIso_id
import Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
import Theorems.hex_9e.hex_55.Thm_SphereOddDegree_subChainToSmall_f_apply
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
attribute [local simp] SphereOddDegree.SphereOrientation.degree_id
attribute [local simp] SphereOddDegree.SphereOrientationPos.degree_id
attribute [local simp] SphereOddDegree.SphereSuspensionTower.isoSucc_zero
attribute [local simp] SphereOddDegree.SphereSuspensionTower.orientation_iso
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.degreeOfIso_id
attribute [local simp] SphereOddDegree.degreeRingEquivOfIso_apply
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply
attribute [local simp] SphereOddDegree.subChainToSmall_f_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
def sInclusion (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
@[simp] theorem sInclusion_hom_apply (S : Set X) (x : S) :
    (ConcreteCategory.hom (sInclusion S)) x = (x : X) := rfl
theorem isSubordinate_pushSimplex_sInclusion (S : Set X) (n : ℕ)
    (τ : singularSimplices (TopCat.of S) n) :
    IsSubordinate S (pushSimplex (sInclusion S) n τ) := by
  rintro _ ⟨x, rfl⟩
  exact (singularSimplexAsContinuousMap (TopCat.of S) n τ x).2
theorem pushSimplex_sInclusion_injective (S : Set X) (n : ℕ) :
    Function.Injective (pushSimplex (sInclusion S) n) := by
  intro τ₁ τ₂ h_eq
  apply ((TopCat.of S).toSSetObjEquiv (Opposite.op ⦋n⦌)).injective
  ext x
  have h := congrArg (fun σ => (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x) h_eq
  exact h
theorem exists_pushSimplex_of_subordinate (S : Set X) (n : ℕ)
    {σ : singularSimplices X n} (hσ : IsSubordinate S σ) :
    ∃ τ, pushSimplex (sInclusion S) n τ = σ := by
  have h_range : Set.range (singularSimplexAsContinuousMap X n σ) ⊆ S := hσ
  let g : C(Delta n, S) :=
    ContinuousMap.mk (fun x => ⟨singularSimplexAsContinuousMap X n σ x, h_range ⟨x, rfl⟩⟩)
  use continuousMapAsSingularSimplex (TopCat.of S) n g
  apply (X.toSSetObjEquiv (Opposite.op ⦋n⦌)).injective
  ext x
  rfl
theorem singularChainMap_sInclusion_mem (S : Set X) (n : ℕ)
    (c : singularChainGroup R (TopCat.of S) n) :
    (singularChainMap R (sInclusion S) n).hom c ∈ subChainSubmodule R X S n := by
  let f : singularChainGroup R (TopCat.of S) n ⟶ ModuleCat.of R (singularChainGroup R X n ⧸ subChainSubmodule R X S n) :=
    singularChainMap R (sInclusion S) n ≫ ModuleCat.ofHom (Submodule.mkQ (subChainSubmodule R X S n))
  have hf : f = 0 := by
    apply Limits.colimit.hom_ext
    intro τ
    have h1 : (Sigma.ι (fun _ : singularSimplices (TopCat.of S) n => ModuleCat.of R R) τ.as ≫ f).hom (1 : R) = 0 := by
      show Submodule.mkQ _ ((singularChainMap R (sInclusion S) n).hom (chainGenerator R (TopCat.of S) n τ.as)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, singularChainMap_generator]
      exact chainGenerator_mem_subChainSubmodule (isSubordinate_pushSimplex_sInclusion S n τ.as)
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h1
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) c
  change (Submodule.mkQ (subChainSubmodule R X S n)) ((singularChainMap R (sInclusion S) n).hom c) = 0 at hc
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
  exact hc
def subChainCorestrict (R : Type) [CommRing R] (X : TopCat.{0}) (S : Set X) :
    ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj (TopCat.of S) ⟶
      subChainComplex R X S where
  f n := ModuleCat.ofHom
    (LinearMap.codRestrict (subChainSubmodule R X S n)
      (singularChainMap R (sInclusion S) n).hom (singularChainMap_sInclusion_mem S n))
  comm' i j hij := by
    obtain ⟨k, hk⟩ := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    have := singularChainMap_boundary_apply R (sInclusion S) j (c : singularChainGroup R (TopCat.of S) (j + 1))
    simp_all [singularBoundary]
    show (subBoundary R X S j).hom ((LinearMap.codRestrict (subChainSubmodule R X S (j + 1)) (singularChainMap R (sInclusion S) (j + 1)).hom (singularChainMap_sInclusion_mem S (j + 1))) c) =
         ⟨(singularChainMap R (sInclusion S) j).hom ((singularBoundary R (TopCat.of S) j).hom c), _⟩
    apply Subtype.ext
    exact this
noncomputable def reindexChainMap (R : Type) [CommRing R] {X Y : TopCat.{0}} (n : ℕ)
    (g : singularSimplices Y n → singularSimplices X n) :
    singularChainGroup R Y n ⟶ singularChainGroup R X n :=
  Limits.Sigma.desc (fun s => Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g s))
@[simp] theorem reindexChainMap_generator {X Y : TopCat.{0}} (n : ℕ)
    (g : singularSimplices Y n → singularSimplices X n) (σ : singularSimplices Y n) :
    (reindexChainMap R n g).hom (chainGenerator R Y n σ) = chainGenerator R X n (g σ) := by
  have key : (Sigma.ι (fun _ : singularSimplices Y n => ModuleCat.of R R) σ) ≫
      (reindexChainMap R n g) = Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g σ) :=
    Sigma.ι_desc _ _
  have := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (1 : R)
  erw [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this
theorem singularChainMap_injective_of_pushSimplex_injective {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (hf : Function.Injective (pushSimplex f n)) :
    Function.Injective (singularChainMap R f n).hom := by
  have : Mono (singularChainMap R f n) :=
    @MonoCoprod.mono_of_injective' (ModuleCat.{0} R) _ _ (singularSimplices Y n) (singularSimplices X n)
      (fun _ => ModuleCat.of R R) (pushSimplex f n) hf _ _ _
  exact (ModuleCat.mono_iff_injective _).mp this
theorem subChainCorestrict_bijective (S : Set X) (n : ℕ) :
    Function.Bijective ((subChainCorestrict R X S).f n).hom := by
  constructor
  · intro x y hxy
    have h_inj := @singularChainMap_injective_of_pushSimplex_injective R _ (TopCat.of S) X (sInclusion S) n
      (pushSimplex_sInclusion_injective S n)
    apply h_inj
    apply Subtype.ext_iff.mp at hxy
    exact hxy
  · rintro ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨σ, hσ, rfl⟩
      obtain ⟨τ, rfl⟩ := exists_pushSimplex_of_subordinate S n hσ
      refine ⟨chainGenerator R (TopCat.of S) n τ, ?_⟩
      apply Subtype.ext
      exact singularChainMap_generator R (sInclusion S) n τ
    | zero =>
      refine ⟨0, ?_⟩
      apply Subtype.ext
      exact map_zero _
    | add u v hu hv hx hy =>
      rcases hx with ⟨u', hu'⟩
      rcases hy with ⟨v', hv'⟩
      refine ⟨u' + v', ?_⟩
      rw [map_add, hu', hv']
      rfl
    | smul a u hu hx =>
      rcases hx with ⟨u', hu'⟩
      refine ⟨a • u', ?_⟩
      rw [map_smul, hu']
      rfl
instance subChainCorestrict_component_isIso (S : Set X) (n : ℕ) :
    IsIso ((subChainCorestrict R X S).f n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (subChainCorestrict_bijective S n)
instance subChainCorestrict_isIso (S : Set X) :
    IsIso (subChainCorestrict R X S) :=
  HomologicalComplex.Hom.isIso_of_components _
def subspaceHomologyIso (S : Set X) (n : ℕ) :
    (subChainComplex R X S).homology n ≅
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).obj (TopCat.of S)).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (asIso (subChainCorestrict R X S))).symm
def subspaceHomologyIsoℤ (X : TopCat.{0}) (S : Set X) (n : ℕ) :
    (subChainComplex ℤ X S).homology n ≅ (singularHomologyℤ n).obj (TopCat.of S) :=
  subspaceHomologyIso S n
end SphereOddDegree


