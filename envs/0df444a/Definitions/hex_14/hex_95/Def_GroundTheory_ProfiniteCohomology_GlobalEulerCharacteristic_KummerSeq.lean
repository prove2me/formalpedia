-- Prove2me | Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
-- name    : GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:52:21.428148+00:00
-- url     : https://prove2.me/theorems/1495c8c0-5fd3-5b01-b106-b21394d3dba7
-- title:
--   Kummer Seq
-- statement:
--   Definitions and structural lemmas for Kummer Seq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/KummerSeq.lean

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Theorems.hex_a0.hex_51.Thm_GroundTheory_ProfCoh_cohomologyConj_mul_apply
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
section Sequence
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
theorem cohomologyMap_res_nsmul_apply (O : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep O] (n i : ℕ)
    (x : cohomology (Rep.res N.subtype O) i) :
    (cohomologyMap ((Rep.resFunctor N.subtype).map (n • 𝟙 O)) i).hom x = n • x := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact cohomologyMap_nsmul_id_apply _ n i x
set_option linter.unusedSectionVars false in
include hS in

theorem nsmul_cohomologyMap_res_f_apply (i : ℕ) (x : cohomology (Rep.res N.subtype T) i) :
    n • (cohomologyMap ((Rep.resFunctor N.subtype).map f) i).hom x = 0 := by
  rw [← cohomologyMap_res_nsmul_apply N O n i]
  exact cohomologyMap_g_cohomologyMap_f_apply
    (S := (ShortComplex.mk f (n • 𝟙 O) w).map (Rep.resFunctor N.subtype)) i x
theorem δ_res_nsmul_apply (i : ℕ) (y : cohomology (Rep.res N.subtype O) i) :
    (δ (shortExact_map_res N hS) i (i + 1) rfl).hom (n • y) = 0 := by
  rw [← cohomologyMap_res_nsmul_apply N O n i]
  exact congrArg (fun φ => φ.hom y) (comp_δ (shortExact_map_res N hS) i (i + 1) rfl)
def kummerResδ (i : ℕ) : cohomology (Rep.res N.subtype O) i →+ cohomology (Rep.res N.subtype T) (i + 1) :=
  (δ (shortExact_map_res N hS) i (i + 1) rfl).hom.toAddMonoidHom
def kummerTorsHom (i : ℕ) :
    cohomology (Rep.res N.subtype T) i →+ TorsN (cohomology (Rep.res N.subtype O) i) n where
  toFun x := ⟨(cohomologyMap ((Rep.resFunctor N.subtype).map f) i).hom x,
    (mem_ker_lsmul_iff n _).2 (nsmul_cohomologyMap_res_f_apply N hS i x)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
include hS in
theorem range_lsmul_le_ker_δ (i : ℕ) :
    LinearMap.range (LinearMap.lsmul ℤ (cohomology (Rep.res N.subtype O) i) (n : ℤ)) ≤
      LinearMap.ker (kummerResδ N hS i).toIntLinearMap := by
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply, natCast_zsmul, AddMonoidHom.coe_toIntLinearMap]
  exact δ_res_nsmul_apply N hS i y
def kummerModNHom (i : ℕ) :
    ModN (cohomology (Rep.res N.subtype O) i) n →+ cohomology (Rep.res N.subtype T) (i + 1) :=
  ((LinearMap.range (LinearMap.lsmul ℤ (cohomology (Rep.res N.subtype O) i) (n : ℤ))).liftQ
    (kummerResδ N hS i).toIntLinearMap
    (range_lsmul_le_ker_δ N hS i)).toAddMonoidHom
variable [N.Normal]
end Sequence
section Action
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [CompactSpace N] {Γ : Type*} [Group Γ] (π : G →* Γ)
  (hπ : Function.Surjective π) (hker : π.ker ≤ N)
include hker in

theorem cohomologyConj_eq_of_map_eq (A : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep A] (i : ℕ)
    {g h : G} (hgh : π g = π h) : cohomologyConj A N i g = cohomologyConj A N i h := by
  refine cohomologyConj_eq_of_mk_eq A N i (QuotientGroup.eq.2 (hker ?_))
  rw [MonoidHom.mem_ker, map_mul, map_inv, hgh, inv_mul_cancel]
@[reducible] def conjActionOf (A : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep A] (i : ℕ) :
    DistribMulAction Γ (cohomology (Rep.res N.subtype A) i) where
  smul γ x := (cohomologyConj A N i (Function.surjInv hπ γ)).hom x
  one_smul x := by
    change (cohomologyConj A N i (Function.surjInv hπ 1)).hom x = x
    rw [cohomologyConj_eq_of_map_eq N π hker A i (h := 1)
      ((Function.surjInv_eq hπ 1).trans (map_one π).symm), cohomologyConj_one]
    rfl
  mul_smul γ δ x := by
    change (cohomologyConj A N i (Function.surjInv hπ (γ * δ))).hom x =
      (cohomologyConj A N i (Function.surjInv hπ γ)).hom
        ((cohomologyConj A N i (Function.surjInv hπ δ)).hom x)
    rw [cohomologyConj_eq_of_map_eq N π hker A i (h := Function.surjInv hπ γ * Function.surjInv hπ δ)
      (by rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]),
      cohomologyConj_mul_apply]
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
variable {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {l : ℕ} {f : T ⟶ O} {w : f ≫ (l • 𝟙 O) = 0} (hS : (ShortComplex.mk f (l • 𝟙 O) w).ShortExact)
end Action
end
end GroundTheory.ProfCoh


