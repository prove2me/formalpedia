-- Prove2me | Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
-- name    : NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:59:50.596594+00:00
-- url     : https://prove2.me/theorems/5bc2bdd9-b8e6-58c6-8994-5dd34d8d0f8c
-- title:
--   Mayer Vietoris
-- statement:
--   Definitions and structural lemmas for Mayer Vietoris, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/MayerVietoris.lean

import Definitions.hex_20.hex_dc.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietorisSES
import Mathlib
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
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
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
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_a9.hex_70.Thm_SphereOddDegree_mvShortComplex_shortExact
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
import Theorems.hex_9e.hex_55.Thm_SphereOddDegree_subChainToSmall_f_apply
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
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply
attribute [local simp] SphereOddDegree.subChainToSmall_f_apply


set_option autoImplicit true
open CategoryTheory Limits TopologicalSpace ShortComplex
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
open Classical
variable (R : Type) [CommRing R] {X : TopCat.{0}}
theorem isZero_biprod_of_isZero {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {A B : C} (hA : IsZero A) (hB : IsZero B) :
    IsZero (A ⊞ B) := by
  have h : 𝟙 (A ⊞ B) = 0 := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      first
        | (simp; done)
        | exact hA.eq_of_src _ _
        | exact hB.eq_of_src _ _
  exact (Limits.IsZero.iff_id_eq_zero _).mpr h
theorem isIso_shortExact_δ
    {S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)} (hS : S.ShortExact)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j)
    (h2i : IsZero (S.X₂.homology i)) (h2j : IsZero (S.X₂.homology j)) :
    IsIso (hS.δ i j hij) := by
  have hmono : Mono (hS.δ i j hij) :=
    (hS.homology_exact₃ i j hij).mono_g (h2i.eq_of_src _ _)
  have hepi : Epi (hS.δ i j hij) :=
    (hS.homology_exact₁ i j hij).epi_f (h2j.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _
theorem mvShortExact (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    (mvShortComplex R U V hUV).ShortExact :=
  mvShortComplex_shortExact R U V hUV
theorem isZero_mvX₂_homology (U V : Opens X) (hUV : U ⊔ V = ⊤) (i : ℕ)
    (hU : IsZero ((subChainComplex R X (U : Set X)).homology i))
    (hV : IsZero ((subChainComplex R X (V : Set X)).homology i)) :
    IsZero ((mvShortComplex R U V hUV).X₂.homology i) := by
  haveI : Limits.PreservesBinaryBiproduct
      (subChainComplex R X (U : Set X)) (subChainComplex R X (V : Set X))
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) i) :=
    Limits.preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  have e : (mvShortComplex R U V hUV).X₂.homology i ≅
      (subChainComplex R X (U : Set X)).homology i
        ⊞ (subChainComplex R X (V : Set X)).homology i :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) i).mapBiprod
      (subChainComplex R X (U : Set X)) (subChainComplex R X (V : Set X))
  exact IsZero.of_iso (isZero_biprod_of_isZero hU hV) e
noncomputable def mvConnectingIso (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j)
    (hUi : IsZero ((subChainComplex R X (U : Set X)).homology i))
    (hVi : IsZero ((subChainComplex R X (V : Set X)).homology i))
    (hUj : IsZero ((subChainComplex R X (U : Set X)).homology j))
    (hVj : IsZero ((subChainComplex R X (V : Set X)).homology j)) :
    (twoOpenCoverSmallChains R U V hUV).homology i
      ≅ (subChainComplex R X ((U : Set X) ∩ (V : Set X))).homology j :=
  have hIso : IsIso ((mvShortExact R U V hUV).δ i j hij) :=
    isIso_shortExact_δ R (mvShortExact R U V hUV) i j hij
      (isZero_mvX₂_homology R U V hUV i hUi hVi)
      (isZero_mvX₂_homology R U V hUV j hUj hVj)
  @asIso _ _ _ _ ((mvShortExact R U V hUV).δ i j hij) hIso
noncomputable def mvHomologyIso (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j)
    (hUi : IsZero ((subChainComplex R X (U : Set X)).homology i))
    (hVi : IsZero ((subChainComplex R X (V : Set X)).homology i))
    (hUj : IsZero ((subChainComplex R X (U : Set X)).homology j))
    (hVj : IsZero ((subChainComplex R X (V : Set X)).homology j)) :
    (singularChainComplex R X).homology i
      ≅ (subChainComplex R X ((U : Set X) ∩ (V : Set X))).homology j :=
  (smallChains_homologyIso R X (twoSetCover U V hUV) i).symm
    ≪≫ mvConnectingIso R U V hUV i j hij hUi hVi hUj hVj
noncomputable def mvHomologyIso_succ (U V : Opens X) (hUV : U ⊔ V = ⊤) (n : ℕ)
    (hUi : IsZero ((subChainComplex R X (U : Set X)).homology (n + 1)))
    (hVi : IsZero ((subChainComplex R X (V : Set X)).homology (n + 1)))
    (hUj : IsZero ((subChainComplex R X (U : Set X)).homology n))
    (hVj : IsZero ((subChainComplex R X (V : Set X)).homology n)) :
    (singularChainComplex R X).homology (n + 1)
      ≅ (subChainComplex R X ((U : Set X) ∩ (V : Set X))).homology n :=
  mvHomologyIso R U V hUV (n + 1) n (by simp [ComplexShape.down_Rel]) hUi hVi hUj hVj
end SphereOddDegree


