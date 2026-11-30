-- Prove2me | Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
-- name    : NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T12:51:44.465752+00:00
-- url     : https://prove2.me/theorems/e480d2dc-c6ab-5b5a-b99f-bc3cd5adf167
-- title:
--   Kronecker Naturality
-- statement:
--   Definitions and structural lemmas for Kronecker Naturality, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/KroneckerNaturality.lean

import Definitions.hex_d9.hex_57.Def_NRR_OddSphereDegree_AlgebraicTopology_H1ClassifierZMod2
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
import Theorems.hex_14.hex_ec.Thm_SphereOddDegree_cocycleClass_surjective
import Theorems.hex_d0.hex_96.Thm_SphereOddDegree_cupPowZMod2_succ
import Theorems.hex_4c.hex_9e.Thm_SphereOddDegree_cupPowZMod2_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_2f.hex_8c.Thm_SphereOddDegree_kroneckerMap_cocycleClass
import Theorems.hex_a7.hex_83.Thm_SphereOddDegree_kroneckerMap_surjective
import Theorems.hex_b6.hex_21.Thm_SphereOddDegree_moduleInjective_ZMod2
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
variable {X Y : TopCat.{0}}
abbrev chainMapZMod2 (f : X ⟶ Y) : chainCxZMod2 X ⟶ chainCxZMod2 Y :=
  ((singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).map f
noncomputable def homologyPushZMod2 (f : X ⟶ Y) (n : ℕ) :
    homologyZMod2 X n ⟶ homologyZMod2 Y n :=
  HomologicalComplex.homologyMap (chainMapZMod2 f) n
noncomputable def homologyDualMap (f : X ⟶ Y) (n : ℕ) :
    homologyDualZMod2 Y n ⟶ homologyDualZMod2 X n :=
  ModuleCat.ofHom (LinearMap.lcomp (ZMod 2) (ZMod 2) (homologyPushZMod2 f n).hom)
@[simp] theorem homologyDualMap_hom_apply (f : X ⟶ Y) (n : ℕ)
    (g : homologyZMod2 Y n →ₗ[ZMod 2] ZMod 2) :
    (homologyDualMap f n).hom g = g.comp (homologyPushZMod2 f n).hom := rfl
theorem zmod2_extend_functional {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (W : Submodule (ZMod 2) M) (f : W →ₗ[ZMod 2] ZMod 2) :
    ∃ g : M →ₗ[ZMod 2] ZMod 2, ∀ w : W, g (w : M) = f w := by
  obtain ⟨g, hg⟩ := (moduleInjective_ZMod2 (ZMod 2)).out W.subtype W.injective_subtype f
  exact ⟨g, fun w => hg w⟩
theorem zmod2_factor_of_ker_le {M N : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    (d : M →ₗ[ZMod 2] N) (φ : M →ₗ[ZMod 2] ZMod 2)
    (h : LinearMap.ker d ≤ LinearMap.ker φ) :
    ∃ η : N →ₗ[ZMod 2] ZMod 2, η.comp d = φ := by
  -- φ descends to M ⧸ ker d, then transports to range d via the first iso theorem,
  -- then extends to all of N by injectivity of F₂.
  set φbar : (M ⧸ LinearMap.ker d) →ₗ[ZMod 2] ZMod 2 := (LinearMap.ker d).liftQ φ h with hφbar
  set e : (M ⧸ LinearMap.ker d) ≃ₗ[ZMod 2] LinearMap.range d := d.quotKerEquivRange with he
  set f0 : (LinearMap.range d) →ₗ[ZMod 2] ZMod 2 := φbar.comp e.symm.toLinearMap with hf0
  obtain ⟨η, hη⟩ := zmod2_extend_functional (LinearMap.range d) f0
  refine ⟨η, ?_⟩
  ext x
  have hmem : d x ∈ LinearMap.range d := ⟨x, rfl⟩
  have h1 : η (d x) = f0 ⟨d x, hmem⟩ := hη ⟨d x, hmem⟩
  have h2 : e.symm ⟨d x, hmem⟩ = Submodule.Quotient.mk x := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he, LinearMap.quotKerEquivRange_apply_mk]
  simp only [LinearMap.comp_apply, h1, hf0, LinearEquiv.coe_coe, h2, hφbar,
    Submodule.liftQ_apply]
theorem mem_range_iCycles_of_d {X : TopCat.{0}} (n : ℕ)
    (x : (chainCxZMod2 X).X (n + 1))
    (hx : ((chainCxZMod2 X).d (n + 1) n).hom x = 0) :
    ∃ c : (chainCxZMod2 X).cycles (n + 1), ((chainCxZMod2 X).iCycles (n + 1)).hom c = x :=
  ⟨(chainCxZMod2 X).cyclesMk x n (by simp [ComplexShape.next_eq']) hx,
    (chainCxZMod2 X).i_cyclesMk x n (by simp [ComplexShape.next_eq']) hx⟩
theorem kroneckerMap_injective (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (kroneckerMap X n).hom := by
  rw [(ModuleCat.mono_iff_injective (kroneckerMap X n)).symm, ModuleCat.mono_iff_injective]
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨φ, hφ, rfl⟩ := cocycleClass_surjective X n a
  have hkf : (kroneckerFunctional X n φ hφ).hom = 0 := by
    rw [← kroneckerMap_cocycleClass X n φ hφ]; exact ha
  have hkf0 : kroneckerFunctional X n φ hφ = 0 := by
    apply ModuleCat.hom_ext; rw [hkf]; rfl
  have hiφ : (chainCxZMod2 X).iCycles n ≫ φ = 0 := by
    rw [← kroneckerFunctional_homologyπ X n φ hφ, hkf0, comp_zero]
  rcases n with _ | m
  · have : Epi ((chainCxZMod2 X).iCycles 0) := by
      have : IsIso ((chainCxZMod2 X).iCycles 0) :=
        (chainCxZMod2 X).isIso_iCycles 0 0 (by simp [ComplexShape.next])
          ((chainCxZMod2 X).shape 0 0 (by simp [ComplexShape.down]))
      infer_instance
    have hφ0 : φ = 0 := by
      rw [← cancel_epi ((chainCxZMod2 X).iCycles 0), hiφ, comp_zero]
    rw [cocycleClass_congr X 0 hφ0 hφ (hφ0 ▸ hφ), cocycleClass_zero]
  · have hkerle : LinearMap.ker ((chainCxZMod2 X).d (m + 1) m).hom
        ≤ LinearMap.ker φ.hom := by
      intro x hx
      simp only [LinearMap.mem_ker] at hx ⊢
      obtain ⟨c, rfl⟩ := mem_range_iCycles_of_d m x hx
      have := congrArg (fun (t : (chainCxZMod2 X).cycles (m + 1) ⟶ _) => t.hom c) hiφ
      simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    obtain ⟨ηlin, hη⟩ := zmod2_factor_of_ker_le
      ((chainCxZMod2 X).d (m + 1) m).hom φ.hom hkerle
    set η : singularCochainGroup (ZMod 2) X m := ModuleCat.ofHom ηlin with hηdef
    have hcob : φ = cochainCoboundary (ZMod 2) X m η := by
      have hstep : cochainCoboundary (ZMod 2) X m η
          = (chainCxZMod2 X).d (m + 1) m ≫ η := rfl
      rw [hstep]
      apply ModuleCat.hom_ext
      show φ.hom = ((chainCxZMod2 X).d (m + 1) m ≫ η).hom
      rw [ModuleCat.hom_comp]
      exact hη.symm
    rw [cocycleClass_congr X (m + 1) hcob hφ
        (cochainCoboundary_cochainCoboundary X m η),
      cocycleClass_coboundary_zero]
theorem kroneckerMap_bijective (X : TopCat.{0}) (n : ℕ) :
    Function.Bijective (kroneckerMap X n).hom :=
  ⟨kroneckerMap_injective X n, kroneckerMap_surjective X n⟩
noncomputable def kroneckerEquiv (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n ≅ homologyDualZMod2 X n :=
  (LinearEquiv.ofBijective (kroneckerMap X n).hom (kroneckerMap_bijective X n)).toModuleIso
end SphereOddDegree


