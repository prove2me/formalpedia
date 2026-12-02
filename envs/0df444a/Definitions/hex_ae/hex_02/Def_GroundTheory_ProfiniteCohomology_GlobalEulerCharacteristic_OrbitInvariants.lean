-- Prove2me | Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
-- name    : GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T15:47:09.856118+00:00
-- url     : https://prove2.me/theorems/ae025f48-a0bb-5a5e-b46c-3a1f6fd752bf
-- title:
--   Orbit Invariants
-- statement:
--   Definitions and structural lemmas for Orbit Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_24.hex_ab.Thm_GroundTheory_ProfCoh_toCartierDualCartierDual_hom_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_24.hex_c1.Thm_GroundTheory_ProfCoh_zmodMulPairing_tmul
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.pairingHom_tmul
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.toCartierDualCartierDual_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.zmodMulPairing_tmul
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
section Restriction
variable {k G H V W : Type*} [CommRing k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V)
end Restriction
section Dual
variable {k G V : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)
end Dual
section Orbits
variable {k Γ X N : Type*} [Field k] [Group Γ] [MulAction Γ X] [AddCommGroup N] [Module k N]
  (σ : Representation k Γ N)
def equivariantFunctions : Submodule k (X → N) where
  carrier := {F | ∀ (g : Γ) (x : X), F (g • x) = σ g (F x)}
  zero_mem' g x := by simp
  add_mem' hF hG g x := by simp [hF g x, hG g x]
  smul_mem' c F hF g x := by simp [hF g x]
theorem exists_smul_eq_out (x : X) : ∃ m : Γ, m • x = (Quotient.mk (orbitRel Γ X) x).out :=
  Quotient.mk_out (s := orbitRel Γ X) x
def orbitMover (x : X) : Γ :=
  (Classical.choose (exists_smul_eq_out (Γ := Γ) x))⁻¹
theorem orbitMover_smul (x : X) : orbitMover (Γ := Γ) x • (Quotient.mk (orbitRel Γ X) x).out = x := by
  rw [orbitMover, inv_smul_eq_iff]
  exact (Classical.choose_spec (exists_smul_eq_out (Γ := Γ) x)).symm
theorem orbitRel_mk_smul (g : Γ) (x : X) :
    Quotient.mk (orbitRel Γ X) (g • x) = Quotient.mk (orbitRel Γ X) x :=
  Quotient.sound (mem_orbit x g)
theorem apply_out_mem_invariants {F : X → N} (hF : F ∈ equivariantFunctions (X := X) σ)
    (ω : orbitRel.Quotient Γ X) :
    F ω.out ∈ (Representation.invariants (σ.comp (MulAction.stabilizer Γ ω.out).subtype)) := fun h => by
  change σ h (F ω.out) = F ω.out
  rw [← hF, mem_stabilizer_iff.1 h.2]
def equivariantFunctionsToPi :
    equivariantFunctions (X := X) σ →ₗ[k]
      ∀ ω : orbitRel.Quotient Γ X, (Representation.invariants (σ.comp (MulAction.stabilizer Γ ω.out).subtype)) where
  toFun F ω := ⟨F.1 ω.out, apply_out_mem_invariants σ F.2 ω⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem equivariantFunctionsToPi_bijective :
    Function.Bijective (equivariantFunctionsToPi (X := X) σ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro F hF
    apply Subtype.ext
    funext x
    have h0 : F.1 (Quotient.mk (orbitRel Γ X) x).out = 0 :=
      congrArg Subtype.val (congrFun hF (Quotient.mk (orbitRel Γ X) x))
    change F.1 x = 0
    rw [← orbitMover_smul (Γ := Γ) x, F.2, h0, map_zero]
  · intro n
    let m : orbitRel.Quotient Γ X → N := fun ω => (n ω).1
    have hm : ∀ ω (h : Γ), h • ω.out = ω.out → σ h (m ω) = m ω := fun ω h hh =>
      (n ω).2 ⟨h, mem_stabilizer_iff.2 hh⟩
    let F : X → N := fun x => σ (orbitMover x) (m (Quotient.mk (orbitRel Γ X) x))
    have hF : F ∈ equivariantFunctions (X := X) σ := by
      intro g x
      set ω := Quotient.mk (orbitRel Γ X) x
      have h1 := orbitMover_smul (Γ := Γ) (g • x)
      rw [orbitRel_mk_smul] at h1
      have h2 := orbitMover_smul (Γ := Γ) x
      change σ (orbitMover (g • x)) (m (Quotient.mk (orbitRel Γ X) (g • x))) =
        σ g (σ (orbitMover x) (m ω))
      rw [orbitRel_mk_smul]
      have hstab : ((g * orbitMover x)⁻¹ * orbitMover (g • x)) • ω.out = ω.out := by
        rw [mul_smul, h1, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_eq_iff, h2]
      calc σ (orbitMover (g • x)) (m ω)
          = σ (g * orbitMover x) (σ ((g * orbitMover x)⁻¹ * orbitMover (g • x)) (m ω)) := by
            rw [← Module.End.mul_apply (σ (g * orbitMover x)), ← map_mul, mul_inv_cancel_left]
        _ = σ (g * orbitMover x) (m ω) := by rw [hm ω _ hstab]
        _ = σ g (σ (orbitMover x) (m ω)) := by rw [map_mul, Module.End.mul_apply]
    refine ⟨⟨F, hF⟩, funext fun ω => Subtype.ext ?_⟩
    change σ (orbitMover ω.out) (m (Quotient.mk (orbitRel Γ X) ω.out)) = m ω
    have h3 := orbitMover_smul (Γ := Γ) ω.out
    have e : Quotient.mk (orbitRel Γ X) ω.out = ω := Quotient.out_eq ω
    rw [e] at h3 ⊢
    exact hm ω _ h3
def equivariantFunctionsEquivPi :
    equivariantFunctions (X := X) σ ≃ₗ[k]
      ∀ ω : orbitRel.Quotient Γ X, (Representation.invariants (σ.comp (MulAction.stabilizer Γ ω.out).subtype)) :=
  LinearEquiv.ofBijective _ (equivariantFunctionsToPi_bijective σ)
variable [Fintype X] [DecidableEq X]
def funTensorEquiv : (X → k) ⊗[k] N ≃ₗ[k] (X → N) :=
  (TensorProduct.comm k (X → k) N).trans (TensorProduct.piScalarRight k k N X)
end Orbits
section DualLine
variable {k G : Type u} [Field k] [Group G] (T M : Rep.{u} k G)
theorem eq_coord_smul_basis (b : Module.Basis (Fin 1) k T) (t : T) : t = b.coord 0 t • b 0 := by
  simpa using (b.sum_repr t).symm
variable (hT : Module.finrank k T = 1)
def lineBasis : Module.Basis (Fin 1) k T :=
  haveI : Module.Finite k T := Module.finite_of_finrank_eq_succ hT
  Module.finBasisOfFinrankEq k T hT
def dualLineMap : (M →ₗ[k] T) →ₗ[k] Module.Dual k (T →ₗ[k] M) :=
  let b : Module.Basis (Fin 1) k T := lineBasis T hT
  LinearMap.mk₂ k (fun f n => b.coord 0 (f (n (b 0))))
    (fun f f' n => by simp) (fun c f n => by simp) (fun f n n' => by simp) (fun c f n => by simp)
theorem dualLineMap_apply (f : M →ₗ[k] T) (n : T →ₗ[k] M) :
    dualLineMap T M hT f n = (lineBasis T hT).coord 0 (f (n (lineBasis T hT 0))) :=
  rfl
theorem dualLineMap_injective : Function.Injective (dualLineMap T M hT) := by
  set b : Module.Basis (Fin 1) k T := lineBasis T hT
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  ext m
  have h0 := LinearMap.congr_fun hf ((b.coord 0).smulRight m)
  rw [dualLineMap_apply, LinearMap.smulRight_apply] at h0
  have h : b.repr (f m) 0 = 0 := by simpa [b] using h0
  rw [LinearMap.zero_apply, eq_coord_smul_basis T b (f m), Module.Basis.coord_apply, h, zero_smul]
def dualLineEquiv [Module.Finite k M] : (M →ₗ[k] T) ≃ₗ[k] Module.Dual k (T →ₗ[k] M) :=
  haveI : Module.Finite k T := Module.finite_of_finrank_eq_succ hT
  LinearMap.linearEquivOfInjective (dualLineMap T M hT) (dualLineMap_injective T M hT) (by
    rw [Subspace.dual_finrank_eq, Module.finrank_linearMap, Module.finrank_linearMap, hT, mul_one,
      one_mul])
end DualLine
end
end GroundTheory.ProfCoh


