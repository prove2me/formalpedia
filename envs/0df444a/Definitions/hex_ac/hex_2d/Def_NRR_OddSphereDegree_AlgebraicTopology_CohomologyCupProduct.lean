-- Prove2me | Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
-- name    : NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:23:41.023659+00:00
-- url     : https://prove2.me/theorems/ac2dbfcb-eb99-5a8b-a49b-f9e986396c72
-- title:
--   Cohomology Cup Product
-- statement:
--   Definitions and structural lemmas for Cohomology Cup Product, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_35.hex_57.Thm_P2M_SphereOddDegree_cochainCupZMod2_coboundary_left__0e47f39ca44a
import Theorems.hex_b2.hex_c9.Thm_P2M_SphereOddDegree_cochainCupZMod2_coboundary_right__fd790c8821af
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
import Theorems.hex_b3.hex_62.Thm_SphereOddDegree_cochainCoboundary_eval
import Theorems.hex_ac.hex_65.Thm_SphereOddDegree_cochainCupZMod2_respects_cocycles
import Theorems.hex_3f.hex_b4.Thm_SphereOddDegree_cochainCup_add_left
import Theorems.hex_cf.hex_58.Thm_SphereOddDegree_cochainCup_add_right
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_fb.hex_2f.Thm_SphereOddDegree_cochainCup_smul_left
import Theorems.hex_41.hex_c9.Thm_SphereOddDegree_cochainCup_smul_right
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_6f.hex_56.Thm_SphereOddDegree_cochain_ext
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
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree
noncomputable section
abbrev cochainCxZMod2 (X : TopCat.{0}) : CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singularCochainComplexZMod2.obj (Opposite.op X)
abbrev cohomologyZMod2 (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (cochainCxZMod2 X).homology n
@[simp] theorem cochainCx_next (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl
def cocycleClass (X : TopCat.{0}) (n : ℕ) (φ : singularCochainGroup (ZMod 2) X n)
    (hφ : cochainCoboundary (ZMod 2) X n φ = 0) : cohomologyZMod2 X n :=
  ((cochainCxZMod2 X).homologyπ n).hom
    ((cochainCxZMod2 X).cyclesMk φ (n + 1) (cochainCx_next n) hφ)
theorem cocycleClass_congr (X : TopCat.{0}) (n : ℕ) {φ φ' : singularCochainGroup (ZMod 2) X n}
    (h : φ = φ') (hφ : cochainCoboundary (ZMod 2) X n φ = 0)
    (hφ' : cochainCoboundary (ZMod 2) X n φ' = 0) :
    cocycleClass X n φ hφ = cocycleClass X n φ' hφ' := by
  subst h; rfl
theorem cochainCoboundary_iCycles (X : TopCat.{0}) (n : ℕ) (c : (cochainCxZMod2 X).cycles n) :
    cochainCoboundary (ZMod 2) X n (((cochainCxZMod2 X).iCycles n).hom c) = 0 := by
  have h := (cochainCxZMod2 X).iCycles_d n (n + 1)
  change ((cochainCxZMod2 X).iCycles n ≫ (cochainCxZMod2 X).d n (n + 1)).hom c = 0
  rw [h]; rfl
theorem cyclesMk_iCycles (X : TopCat.{0}) (n : ℕ) (c : (cochainCxZMod2 X).cycles n) :
    (cochainCxZMod2 X).cyclesMk (((cochainCxZMod2 X).iCycles n).hom c) (n + 1)
        (cochainCx_next n) (cochainCoboundary_iCycles X n c) = c := by
  apply (ModuleCat.mono_iff_injective ((cochainCxZMod2 X).iCycles n)).1 inferInstance
  exact (cochainCxZMod2 X).i_cyclesMk _ _ _ _
theorem cocycleClass_zero (X : TopCat.{0}) (n : ℕ)
    (h0 : cochainCoboundary (ZMod 2) X n (0 : singularCochainGroup (ZMod 2) X n) = 0) :
    cocycleClass X n 0 h0 = 0 := by
  dsimp [cocycleClass]
  have h : (cochainCxZMod2 X).cyclesMk (0 : singularCochainGroup (ZMod 2) X n) (n + 1)
      (cochainCx_next n) h0 = 0 := by
    apply (ModuleCat.mono_iff_injective ((cochainCxZMod2 X).iCycles n)).1 inferInstance
    have h_mk := (cochainCxZMod2 X).i_cyclesMk (0 : singularCochainGroup (ZMod 2) X n) (n + 1) (cochainCx_next n) h0
    rw [map_zero]
    exact h_mk
  rw [h, map_zero]
theorem cochainCoboundary_cochainCoboundary (X : TopCat.{0}) (m : ℕ)
    (η : singularCochainGroup (ZMod 2) X m) :
    cochainCoboundary (ZMod 2) X (m + 1) (cochainCoboundary (ZMod 2) X m η) = 0 := by
  change ((cochainCxZMod2 X).d m (m + 1) ≫ (cochainCxZMod2 X).d (m + 1) (m + 2)).hom η = 0
  rw [(cochainCxZMod2 X).d_comp_d]; rfl
theorem cocycleClass_coboundary_zero (X : TopCat.{0}) (m : ℕ)
    (η : singularCochainGroup (ZMod 2) X m)
    (hcoc : cochainCoboundary (ZMod 2) X (m + 1) (cochainCoboundary (ZMod 2) X m η) = 0) :
    cocycleClass X (m + 1) (cochainCoboundary (ZMod 2) X m η) hcoc = 0 := by
  have h : (cochainCxZMod2 X).cyclesMk (cochainCoboundary (ZMod 2) X m η) (m + 2) (cochainCx_next (m + 1)) hcoc = (cochainCxZMod2 X).toCycles m (m + 1) η := by
    apply (ModuleCat.mono_iff_injective ((cochainCxZMod2 X).iCycles (m + 1))).1 inferInstance
    have h_mk := (cochainCxZMod2 X).i_cyclesMk (cochainCoboundary (ZMod 2) X m η) (m + 2) (cochainCx_next (m + 1)) hcoc
    have hto := HomologicalComplex.toCycles_i (cochainCxZMod2 X) m (m + 1)
    have hto_app := congrArg (fun (f : (cochainCxZMod2 X).X m ⟶ (cochainCxZMod2 X).X (m + 1)) => f.hom η) hto
    dsimp at hto_app
    exact h_mk.trans hto_app.symm
  dsimp [cocycleClass]
  rw [h]
  have hcomp := HomologicalComplex.toCycles_comp_homologyπ (cochainCxZMod2 X) m (m + 1)
  have hcomp_app := congrArg (fun (f : (cochainCxZMod2 X).X m ⟶ (cochainCxZMod2 X).homology (m + 1)) => f.hom η) hcomp
  dsimp at hcomp_app
  exact hcomp_app
theorem cocycleClass_cast (X : TopCat.{0}) {m m' : ℕ} (h : m = m')
    (φ : singularCochainGroup (ZMod 2) X m) (hφ : cochainCoboundary (ZMod 2) X m φ = 0)
    (hφ' : cochainCoboundary (ZMod 2) X m' (cochainCast h φ) = 0) :
    cocycleClass X m' (cochainCast h φ) hφ' =
      (eqToHom (by rw [h]) : cohomologyZMod2 X m ⟶ cohomologyZMod2 X m').hom
        (cocycleClass X m φ hφ) := by
  subst h
  rfl
theorem cocycleClass_cast_coboundary_zero (X : TopCat.{0}) (m m' : ℕ) (h : m + 1 = m')
    (η : singularCochainGroup (ZMod 2) X m)
    (hcoc : cochainCoboundary (ZMod 2) X m' (cochainCast h (cochainCoboundary (ZMod 2) X m η)) = 0) :
    cocycleClass X m' (cochainCast h (cochainCoboundary (ZMod 2) X m η)) hcoc = 0 := by
  rw [cocycleClass_cast X h (cochainCoboundary (ZMod 2) X m η)
        (cochainCoboundary_cochainCoboundary X m η) hcoc,
    cocycleClass_coboundary_zero]
  simp
def cupRightMor (X : TopCat.{0}) (p q : ℕ) (ψ : singularCochainGroup (ZMod 2) X q) :
    (cochainCxZMod2 X).X p ⟶ (cochainCxZMod2 X).X (p + q) :=
  ModuleCat.ofHom
    { toFun := fun φ => cochainCup p q φ ψ
      map_add' := fun φ φ' => cochainCup_add_left p q φ φ' ψ
      map_smul' := fun s φ => cochainCup_smul_left p q s φ ψ }
@[simp] theorem cupRightMor_hom (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (φ : (cochainCxZMod2 X).X p) :
    (cupRightMor X p q ψ).hom φ = cochainCup p q φ ψ := rfl
def cupLeftFixedMor (X : TopCat.{0}) (p q : ℕ) (φ : singularCochainGroup (ZMod 2) X p) :
    (cochainCxZMod2 X).X q ⟶ (cochainCxZMod2 X).X (p + q) :=
  ModuleCat.ofHom
    { toFun := fun ψ => cochainCup p q φ ψ
      map_add' := fun ψ ψ' => cochainCup_add_right p q φ ψ ψ'
      map_smul' := fun s ψ => cochainCup_smul_right p q s φ ψ }
@[simp] theorem cupLeftFixedMor_hom (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : (cochainCxZMod2 X).X q) :
    (cupLeftFixedMor X p q φ).hom ψ = cochainCup p q φ ψ := rfl
theorem cupRight_cocycle_cond (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    ((cochainCxZMod2 X).iCycles p ≫ cupRightMor X p q ψ) ≫ (cochainCxZMod2 X).d (p + q) (p + q + 1)
      = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  show cochainCoboundary (ZMod 2) X (p + q)
      (cochainCup p q (((cochainCxZMod2 X).iCycles p).hom c) ψ) = 0
  exact cochainCupZMod2_respects_cocycles p q _ ψ (cochainCoboundary_iCycles X p c) hψ
theorem cupLeftFixed_cocycle_cond (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    ((cochainCxZMod2 X).iCycles q ≫ cupLeftFixedMor X p q φ) ≫
        (cochainCxZMod2 X).d (p + q) (p + q + 1) = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  show cochainCoboundary (ZMod 2) X (p + q)
      (cochainCup p q φ (((cochainCxZMod2 X).iCycles q).hom c)) = 0
  exact cochainCupZMod2_respects_cocycles p q φ _ hφ (cochainCoboundary_iCycles X q c)
def cupLeftMor (X : TopCat.{0}) (p q : ℕ) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    (cochainCxZMod2 X).cycles p ⟶ cohomologyZMod2 X (p + q) :=
  (cochainCxZMod2 X).liftCycles ((cochainCxZMod2 X).iCycles p ≫ cupRightMor X p q ψ) (p + q + 1)
      (cochainCx_next (p + q)) (cupRight_cocycle_cond X p q ψ hψ)
    ≫ (cochainCxZMod2 X).homologyπ (p + q)
def cupRightMor' (X : TopCat.{0}) (p q : ℕ) (φ : singularCochainGroup (ZMod 2) X p)
    (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    (cochainCxZMod2 X).cycles q ⟶ cohomologyZMod2 X (p + q) :=
  (cochainCxZMod2 X).liftCycles ((cochainCxZMod2 X).iCycles q ≫ cupLeftFixedMor X p q φ) (p + q + 1)
      (cochainCx_next (p + q)) (cupLeftFixed_cocycle_cond X p q φ hφ)
    ≫ (cochainCxZMod2 X).homologyπ (p + q)
theorem cupLeftMor_cyclesMk (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    (cupLeftMor X p q ψ hψ).hom
        ((cochainCxZMod2 X).cyclesMk φ (p + 1) (cochainCx_next p) hφ)
      = cocycleClass X (p + q) (cochainCup p q φ ψ)
          (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ) := by
  dsimp [cupLeftMor, cocycleClass]
  congr 1
  apply (ModuleCat.mono_iff_injective ((cochainCxZMod2 X).iCycles (p + q))).1 inferInstance
  have h_mk := (cochainCxZMod2 X).i_cyclesMk (cochainCup p q φ ψ) (p + q + 1) (cochainCx_next (p + q)) (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ)
  have h_lift := congrArg (fun (f : (cochainCxZMod2 X).cycles p ⟶ (cochainCxZMod2 X).X (p + q)) =>
      f.hom ((cochainCxZMod2 X).cyclesMk φ (p + 1) (cochainCx_next p) hφ))
    ((cochainCxZMod2 X).liftCycles_i ((cochainCxZMod2 X).iCycles p ≫ cupRightMor X p q ψ) (p + q + 1) (cochainCx_next (p + q)) (cupRight_cocycle_cond X p q ψ hψ))
  dsimp at h_lift
  have h_eval : ((cochainCxZMod2 X).iCycles p ≫ cupRightMor X p q ψ).hom ((cochainCxZMod2 X).cyclesMk φ (p + 1) (cochainCx_next p) hφ) = cochainCup p q φ ψ := by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cupRightMor_hom]
    exact congrArg (fun x => cochainCup p q x ψ) ((cochainCxZMod2 X).i_cyclesMk φ (p + 1) (cochainCx_next p) hφ)
  exact h_lift.trans (h_eval.trans h_mk.symm)
theorem cupRightMor'_cyclesMk (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    (cupRightMor' X p q φ hφ).hom
        ((cochainCxZMod2 X).cyclesMk ψ (q + 1) (cochainCx_next q) hψ)
      = cocycleClass X (p + q) (cochainCup p q φ ψ)
          (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ) := by
  dsimp [cupRightMor', cocycleClass]
  congr 1
  apply (ModuleCat.mono_iff_injective ((cochainCxZMod2 X).iCycles (p + q))).1 inferInstance
  have h_mk := (cochainCxZMod2 X).i_cyclesMk (cochainCup p q φ ψ) (p + q + 1) (cochainCx_next (p + q)) (cochainCupZMod2_respects_cocycles p q φ ψ hφ hψ)
  have h_lift := congrArg (fun (f : (cochainCxZMod2 X).cycles q ⟶ (cochainCxZMod2 X).X (p + q)) =>
      f.hom ((cochainCxZMod2 X).cyclesMk ψ (q + 1) (cochainCx_next q) hψ))
    ((cochainCxZMod2 X).liftCycles_i ((cochainCxZMod2 X).iCycles q ≫ cupLeftFixedMor X p q φ) (p + q + 1) (cochainCx_next (p + q)) (cupLeftFixed_cocycle_cond X p q φ hφ))
  dsimp at h_lift
  have h_eval : ((cochainCxZMod2 X).iCycles q ≫ cupLeftFixedMor X p q φ).hom ((cochainCxZMod2 X).cyclesMk ψ (q + 1) (cochainCx_next q) hψ) = cochainCup p q φ ψ := by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cupLeftFixedMor_hom]
    exact congrArg (fun y => cochainCup p q φ y) ((cochainCxZMod2 X).i_cyclesMk ψ (q + 1) (cochainCx_next q) hψ)
  exact h_lift.trans (h_eval.trans h_mk.symm)
theorem cupLeftMor_apply (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0)
    (c : (cochainCxZMod2 X).cycles p) :
    (cupLeftMor X p q ψ hψ).hom c
      = cocycleClass X (p + q) (cochainCup p q (((cochainCxZMod2 X).iCycles p).hom c) ψ)
          (cochainCupZMod2_respects_cocycles p q _ ψ (cochainCoboundary_iCycles X p c) hψ) := by
  conv_lhs => rw [← cyclesMk_iCycles X p c]
  exact cupLeftMor_cyclesMk X p q ψ hψ (((cochainCxZMod2 X).iCycles p).hom c)
    (cochainCoboundary_iCycles X p c)
theorem cupRightMor'_apply (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (c : (cochainCxZMod2 X).cycles q) :
    (cupRightMor' X p q φ hφ).hom c
      = cocycleClass X (p + q) (cochainCup p q φ (((cochainCxZMod2 X).iCycles q).hom c))
          (cochainCupZMod2_respects_cocycles p q φ _ hφ (cochainCoboundary_iCycles X q c)) := by
  conv_lhs => rw [← cyclesMk_iCycles X q c]
  exact cupRightMor'_cyclesMk X p q φ hφ (((cochainCxZMod2 X).iCycles q).hom c)
    (cochainCoboundary_iCycles X q c)
theorem cocycleClass_eq_zero_of_eq (X : TopCat.{0}) (n : ℕ)
    {φ φ' : singularCochainGroup (ZMod 2) X n} (h : φ = φ')
    (hφ : cochainCoboundary (ZMod 2) X n φ = 0)
    (hφ' : cochainCoboundary (ZMod 2) X n φ' = 0)
    (h0 : cocycleClass X n φ' hφ' = 0) :
    cocycleClass X n φ hφ = 0 :=
  (cocycleClass_congr X n h hφ hφ').trans h0
theorem cocycleClass_cup_coboundary_left_zero (X : TopCat.{0}) (m q : ℕ)
    (η : singularCochainGroup (ZMod 2) X m) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0)
    (hcoc : cochainCoboundary (ZMod 2) X (m + 1 + q)
        (cochainCup (m + 1) q (cochainCoboundary (ZMod 2) X m η) ψ) = 0) :
    cocycleClass X (m + 1 + q)
        (cochainCup (m + 1) q (cochainCoboundary (ZMod 2) X m η) ψ) hcoc = 0 := by
  refine cocycleClass_eq_zero_of_eq X (m + 1 + q)
    (cochainCupZMod2_coboundary_left' m q η ψ hψ) hcoc ?_ ?_
  · rw [← cochainCupZMod2_coboundary_left' m q η ψ hψ]; exact hcoc
  · exact cocycleClass_cast_coboundary_zero X (m + q) (m + 1 + q) (aw_degree_left_succ m q).symm
      (cochainCup m q η ψ) _
theorem cocycleClass_cup_coboundary_right_zero (X : TopCat.{0}) (p m : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (η : singularCochainGroup (ZMod 2) X m)
    (hcoc : cochainCoboundary (ZMod 2) X (p + (m + 1))
        (cochainCup p (m + 1) φ (cochainCoboundary (ZMod 2) X m η)) = 0) :
    cocycleClass X (p + (m + 1))
        (cochainCup p (m + 1) φ (cochainCoboundary (ZMod 2) X m η)) hcoc = 0 := by
  refine cocycleClass_eq_zero_of_eq X (p + (m + 1))
    (cochainCupZMod2_coboundary_right' p m φ η hφ) hcoc ?_ ?_
  · rw [← cochainCupZMod2_coboundary_right' p m φ η hφ]; exact hcoc
  · exact cocycleClass_cast_coboundary_zero X (p + m) (p + (m + 1)) (aw_degree_right_succ p m).symm
      (cochainCup p m φ η) _
theorem cocycleClass_cup_d_left_zero (X : TopCat.{0}) (q i p : ℕ)
    (η : (cochainCxZMod2 X).X i) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0)
    (hcoc : cochainCoboundary (ZMod 2) X (p + q)
        (cochainCup p q (((cochainCxZMod2 X).d i p).hom η) ψ) = 0) :
    cocycleClass X (p + q) (cochainCup p q (((cochainCxZMod2 X).d i p).hom η) ψ) hcoc = 0 := by
  by_cases h : (ComplexShape.up ℕ).Rel i p
  · obtain rfl : i + 1 = p := h
    exact cocycleClass_cup_coboundary_left_zero X i q η ψ hψ hcoc
  · have hz : cochainCup p q (((cochainCxZMod2 X).d i p).hom η) ψ = 0 := by
      rw [(cochainCxZMod2 X).shape i p h, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact cochainCup_zero_left p q ψ
    exact cocycleClass_eq_zero_of_eq X (p + q) hz hcoc (map_zero _)
      (cocycleClass_zero X (p + q) (map_zero _))
theorem cocycleClass_cup_d_right_zero (X : TopCat.{0}) (p i q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0)
    (η : (cochainCxZMod2 X).X i)
    (hcoc : cochainCoboundary (ZMod 2) X (p + q)
        (cochainCup p q φ (((cochainCxZMod2 X).d i q).hom η)) = 0) :
    cocycleClass X (p + q) (cochainCup p q φ (((cochainCxZMod2 X).d i q).hom η)) hcoc = 0 := by
  by_cases h : (ComplexShape.up ℕ).Rel i q
  · obtain rfl : i + 1 = q := h
    exact cocycleClass_cup_coboundary_right_zero X p i φ hφ η hcoc
  · have hz : cochainCup p q φ (((cochainCxZMod2 X).d i q).hom η) = 0 := by
      rw [(cochainCxZMod2 X).shape i q h, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact cochainCup_zero_right p q φ
    exact cocycleClass_eq_zero_of_eq X (p + q) hz hcoc (map_zero _)
      (cocycleClass_zero X (p + q) (map_zero _))
theorem cupLeftMor_toCycles (X : TopCat.{0}) (p q : ℕ)
    (ψ : singularCochainGroup (ZMod 2) X q) (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    (cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev p) p ≫ cupLeftMor X p q ψ hψ = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro η
  show (cupLeftMor X p q ψ hψ).hom
      (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev p) p).hom η) = 0
  rw [cupLeftMor_apply]
  have heq : cochainCup p q (((cochainCxZMod2 X).iCycles p).hom
        (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev p) p).hom η)) ψ
      = cochainCup p q (((cochainCxZMod2 X).d ((ComplexShape.up ℕ).prev p) p).hom η) ψ := by
    rw [← ModuleCat.comp_apply, (cochainCxZMod2 X).toCycles_i]
  refine cocycleClass_eq_zero_of_eq X (p + q) heq _ ?_ ?_
  · rw [← heq]
    exact cochainCupZMod2_respects_cocycles p q _ ψ (cochainCoboundary_iCycles X p _) hψ
  · exact cocycleClass_cup_d_left_zero X q ((ComplexShape.up ℕ).prev p) p η ψ hψ _
theorem cupRightMor'_toCycles (X : TopCat.{0}) (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    (cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev q) q ≫ cupRightMor' X p q φ hφ = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro η
  show (cupRightMor' X p q φ hφ).hom
      (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev q) q).hom η) = 0
  rw [cupRightMor'_apply]
  have heq : cochainCup p q φ (((cochainCxZMod2 X).iCycles q).hom
        (((cochainCxZMod2 X).toCycles ((ComplexShape.up ℕ).prev q) q).hom η))
      = cochainCup p q φ (((cochainCxZMod2 X).d ((ComplexShape.up ℕ).prev q) q).hom η) := by
    rw [← ModuleCat.comp_apply, (cochainCxZMod2 X).toCycles_i]
  refine cocycleClass_eq_zero_of_eq X (p + q) heq _ ?_ ?_
  · rw [← heq]
    exact cochainCupZMod2_respects_cocycles p q φ _ hφ (cochainCoboundary_iCycles X q _)
  · exact cocycleClass_cup_d_right_zero X p ((ComplexShape.up ℕ).prev q) q φ hφ η _
def cupHomologyLeft (X : TopCat.{0}) (p q : ℕ) (ψ : singularCochainGroup (ZMod 2) X q)
    (hψ : cochainCoboundary (ZMod 2) X q ψ = 0) :
    cohomologyZMod2 X p ⟶ cohomologyZMod2 X (p + q) :=
  ((cochainCxZMod2 X).homologyIsCokernel ((ComplexShape.up ℕ).prev p) p rfl).desc
    (CokernelCofork.ofπ (cupLeftMor X p q ψ hψ) (cupLeftMor_toCycles X p q ψ hψ))
def cupHomologyRight (X : TopCat.{0}) (p q : ℕ) (φ : singularCochainGroup (ZMod 2) X p)
    (hφ : cochainCoboundary (ZMod 2) X p φ = 0) :
    cohomologyZMod2 X q ⟶ cohomologyZMod2 X (p + q) :=
  ((cochainCxZMod2 X).homologyIsCokernel ((ComplexShape.up ℕ).prev q) q rfl).desc
    (CokernelCofork.ofπ (cupRightMor' X p q φ hφ) (cupRightMor'_toCycles X p q φ hφ))
def classCycleRepr (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    (cochainCxZMod2 X).cycles n :=
  Function.surjInv
    ((ModuleCat.epi_iff_surjective ((cochainCxZMod2 X).homologyπ n)).1 inferInstance) a
def classRepr (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    singularCochainGroup (ZMod 2) X n :=
  ((cochainCxZMod2 X).iCycles n).hom (classCycleRepr X n a)
theorem classRepr_isCocycle (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    cochainCoboundary (ZMod 2) X n (classRepr X n a) = 0 :=
  cochainCoboundary_iCycles X n (classCycleRepr X n a)
def cupZMod2 {X : TopCat.{0}} {p q : ℕ} (a : cohomologyZMod2 X p) (b : cohomologyZMod2 X q) :
    cohomologyZMod2 X (p + q) :=
  (cupHomologyLeft X p q (classRepr X q b) (classRepr_isCocycle X q b)).hom a
def cohPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    cohomologyZMod2 Y n ⟶ cohomologyZMod2 X n :=
  (singularCohomologyZMod2 n).map f.op
theorem cochainPullback_cochainCoboundary {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) :
    cochainCoboundary (ZMod 2) X n (cochainPullback f n φ)
      = cochainPullback f (n + 1) (cochainCoboundary (ZMod 2) Y n φ) := by
  have hcomm := ((singularCochainComplexZMod2).map f.op).comm n (n + 1)
  have h := congrArg (fun (g : (cochainCxZMod2 Y).X n ⟶ (cochainCxZMod2 X).X (n + 1)) => g.hom φ) hcomm
  dsimp at h
  exact h
theorem cochainPullback_cocycle {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : singularCochainGroup (ZMod 2) Y n) (hφ : cochainCoboundary (ZMod 2) Y n φ = 0) :
    cochainCoboundary (ZMod 2) X n (cochainPullback f n φ) = 0 := by
  rw [cochainPullback_cochainCoboundary, hφ]
  show (((singularCochainComplexZMod2).map f.op).f (n + 1)).hom 0 = 0
  rw [map_zero]
theorem cochainCoboundary_cochainOne (X : TopCat.{0}) :
    cochainCoboundary (ZMod 2) X 0 (cochainOne (R := ZMod 2) (Z := X)) = 0 := by
  apply cochain_ext; intro σ; rw [cochainCoboundary_eval]; simp [cochainOne_eval];
  grind +splitIndPred
def oneZMod2 (X : TopCat.{0}) : cohomologyZMod2 X 0 :=
  cocycleClass X 0 (cochainOne (R := ZMod 2) (Z := X)) (cochainCoboundary_cochainOne X)
def cupPowZMod2 {X : TopCat.{0}} (a : cohomologyZMod2 X 1) : (n : ℕ) → cohomologyZMod2 X n
  | 0 => oneZMod2 X
  | (n + 1) => cupZMod2 (cupPowZMod2 a n) a
theorem cochainPow_cocycle (X : TopCat.{0}) (φ : singularCochainGroup (ZMod 2) X 1)
    (hφ : cochainCoboundary (ZMod 2) X 1 φ = 0) :
    ∀ n, cochainCoboundary (ZMod 2) X n (cochainPow φ n) = 0
  | 0 => cochainCoboundary_cochainOne X
  | (n + 1) => by
      rw [cochainPow_succ]
      exact cochainCupZMod2_respects_cocycles n 1 _ φ (cochainPow_cocycle X φ hφ n) hφ
end
end SphereOddDegree


