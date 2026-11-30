-- Prove2me | Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
-- name    : NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:44:20.061986+00:00
-- url     : https://prove2.me/theorems/d9574482-55f0-5b50-a920-9ce4a7769d47
-- title:
--   H1 Classifier ZMod2
-- statement:
--   Definitions and structural lemmas for H1 Classifier ZMod2, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/H1ClassifierZMod2.lean

import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Ideal.Lattice
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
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
import Theorems.hex_d0.hex_96.Thm_SphereOddDegree_cupPowZMod2_succ
import Theorems.hex_4c.hex_9e.Thm_SphereOddDegree_cupPowZMod2_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCast_cast
attribute [local simp] SphereOddDegree.cochainCast_zero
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
attribute [local simp] SphereOddDegree.cupPowZMod2_succ
attribute [local simp] SphereOddDegree.cupPowZMod2_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
namespace SphereOddDegree
abbrev chainCxZMod2 (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).obj X
abbrev homologyZMod2 (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (chainCxZMod2 X).homology n
abbrev homologyDualZMod2 (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (homologyZMod2 X n →ₗ[ZMod 2] ZMod 2)
theorem toCycles_iCycles_cochain_zero (X : TopCat.{0}) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) X n) (hφ : cochainCoboundary (ZMod 2) X n φ = 0) :
    (chainCxZMod2 X).toCycles (n + 1) n ≫ ((chainCxZMod2 X).iCycles n ≫ φ) = 0 := by
  rw [← Category.assoc, HomologicalComplex.toCycles_i]
  exact hφ
def kroneckerFunctional (X : TopCat.{0}) (n : ℕ) (φ : singularCochainGroup (ZMod 2) X n)
    (hφ : cochainCoboundary (ZMod 2) X n φ = 0) :
    homologyZMod2 X n ⟶ ModuleCat.of (ZMod 2) (ZMod 2) :=
  ((chainCxZMod2 X).homologyIsCokernel (n + 1) n (by simp [ComplexShape.prev])).desc
    (CokernelCofork.ofπ ((chainCxZMod2 X).iCycles n ≫ φ)
      (toCycles_iCycles_cochain_zero X n φ hφ))
theorem kroneckerFunctional_homologyπ (X : TopCat.{0}) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) X n) (hφ : cochainCoboundary (ZMod 2) X n φ = 0) :
    (chainCxZMod2 X).homologyπ n ≫ kroneckerFunctional X n φ hφ
      = (chainCxZMod2 X).iCycles n ≫ φ :=
  ((chainCxZMod2 X).homologyIsCokernel (n + 1) n (by simp [ComplexShape.prev])).fac
    (CokernelCofork.ofπ ((chainCxZMod2 X).iCycles n ≫ φ)
      (toCycles_iCycles_cochain_zero X n φ hφ)) WalkingParallelPair.one
theorem kroneckerFunctional_apply (X : TopCat.{0}) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) X n) (hφ : cochainCoboundary (ZMod 2) X n φ = 0)
    (c : (chainCxZMod2 X).cycles n) :
    (kroneckerFunctional X n φ hφ).hom (((chainCxZMod2 X).homologyπ n).hom c)
      = φ.hom (((chainCxZMod2 X).iCycles n).hom c) := by
  have h := kroneckerFunctional_homologyπ X n φ hφ
  have h2 := congrArg
    (fun (m : (chainCxZMod2 X).cycles n ⟶ ModuleCat.of (ZMod 2) (ZMod 2)) => m.hom c) h
  exact h2
theorem kroneckerFunctional_iCycles_add (X : TopCat.{0}) (n : ℕ)
    (c c' : (cochainCxZMod2 X).cycles n) :
    (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom (c + c'))
        (cochainCoboundary_iCycles X n (c + c'))).hom
      = (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom c)
          (cochainCoboundary_iCycles X n c)).hom
        + (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom c')
            (cochainCoboundary_iCycles X n c')).hom := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((chainCxZMod2 X).homologyπ n)).1 inferInstance x
  have h_add := kroneckerFunctional_apply X n (((cochainCxZMod2 X).iCycles n).hom (c + c')) (cochainCoboundary_iCycles X n (c + c')) z
  have h_c := kroneckerFunctional_apply X n (((cochainCxZMod2 X).iCycles n).hom c) (cochainCoboundary_iCycles X n c) z
  have h_c' := kroneckerFunctional_apply X n (((cochainCxZMod2 X).iCycles n).hom c') (cochainCoboundary_iCycles X n c') z
  rw [h_add, LinearMap.add_apply, h_c, h_c']
  have hmap : ((cochainCxZMod2 X).iCycles n).hom (c + c')
      = ((cochainCxZMod2 X).iCycles n).hom c + ((cochainCxZMod2 X).iCycles n).hom c' := map_add _ c c'
  rw [hmap]
  rfl
theorem kroneckerFunctional_iCycles_smul (X : TopCat.{0}) (n : ℕ) (s : ZMod 2)
    (c : (cochainCxZMod2 X).cycles n) :
    (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom (s • c))
        (cochainCoboundary_iCycles X n (s • c))).hom
      = s • (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom c)
          (cochainCoboundary_iCycles X n c)).hom := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((chainCxZMod2 X).homologyπ n)).1 inferInstance x
  have h_smul := kroneckerFunctional_apply X n (((cochainCxZMod2 X).iCycles n).hom (s • c)) (cochainCoboundary_iCycles X n (s • c)) z
  have h_c := kroneckerFunctional_apply X n (((cochainCxZMod2 X).iCycles n).hom c) (cochainCoboundary_iCycles X n c) z
  rw [h_smul, LinearMap.smul_apply, h_c]
  have hmap : ((cochainCxZMod2 X).iCycles n).hom (s • c)
      = s • ((cochainCxZMod2 X).iCycles n).hom c := map_smul _ s c
  rw [hmap]
  rfl
def kroneckerCyclesMap (X : TopCat.{0}) (n : ℕ) :
    (cochainCxZMod2 X).cycles n ⟶ homologyDualZMod2 X n :=
  ModuleCat.ofHom
    { toFun := fun c =>
        (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom c)
          (cochainCoboundary_iCycles X n c)).hom
      map_add' := kroneckerFunctional_iCycles_add X n
      map_smul' := kroneckerFunctional_iCycles_smul X n }
@[simp] theorem kroneckerCyclesMap_hom_apply (X : TopCat.{0}) (n : ℕ)
    (c : (cochainCxZMod2 X).cycles n) :
    (kroneckerCyclesMap X n).hom c
      = (kroneckerFunctional X n (((cochainCxZMod2 X).iCycles n).hom c)
          (cochainCoboundary_iCycles X n c)).hom := rfl
theorem kroneckerCyclesMap_toCycles (X : TopCat.{0}) (n : ℕ) :
    (cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev n) n ≫ kroneckerCyclesMap X n = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro w
  show (kroneckerCyclesMap X n).hom (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev n) n).hom w) = 0
  rw [kroneckerCyclesMap_hom_apply]
  apply LinearMap.ext; intro x
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((chainCxZMod2 X).homologyπ n)).1 inferInstance x
  have h_w := kroneckerFunctional_apply X n (((cochainCxZMod2 X).iCycles n).hom
      (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev n) n).hom w)) (cochainCoboundary_iCycles X n _) z
  rw [h_w, LinearMap.zero_apply]
  have heq : ((cochainCxZMod2 X).iCycles n).hom
      (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev n) n).hom w)
      = (((cochainCxZMod2 X).d ((ComplexShape.up ℕ).prev n) n).hom w) := by
    rw [← ModuleCat.comp_apply, (cochainCxZMod2 X).toCycles_i]
  rw [heq]
  by_cases h : (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev n) n
  · have hcob : (((cochainCxZMod2 X).d ((ComplexShape.up ℕ).prev n) n).hom w)
        = (chainCxZMod2 X).d n ((ComplexShape.up ℕ).prev n) ≫ w := rfl
    rw [hcob]
    have h_comp : ((chainCxZMod2 X).d n ((ComplexShape.up ℕ).prev n) ≫ w).hom (((chainCxZMod2 X).iCycles n).hom z)
        = w.hom ((((chainCxZMod2 X).iCycles n ≫ (chainCxZMod2 X).d n ((ComplexShape.up ℕ).prev n)).hom) z) := by
      change w.hom (((chainCxZMod2 X).d n ((ComplexShape.up ℕ).prev n)).hom (((chainCxZMod2 X).iCycles n).hom z)) = _
      rfl
    have h_zero : (chainCxZMod2 X).iCycles n ≫ (chainCxZMod2 X).d n ((ComplexShape.up ℕ).prev n) = 0 :=
      (chainCxZMod2 X).iCycles_d n ((ComplexShape.up ℕ).prev n)
    rw [h_comp, h_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact map_zero _
  · have hz : ((cochainCxZMod2 X).d ((ComplexShape.up ℕ).prev n) n).hom w = 0 := by
      rw [(cochainCxZMod2 X).shape ((ComplexShape.up ℕ).prev n) n h, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [hz]
    rfl
def kroneckerMap (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n ⟶ homologyDualZMod2 X n :=
  ((cochainCxZMod2 X).homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl).desc
    (CokernelCofork.ofπ (kroneckerCyclesMap X n) (kroneckerCyclesMap_toCycles X n))
end SphereOddDegree


