-- Prove2me | Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:22:41.832077+00:00
-- url     : https://prove2.me/theorems/cf8f15f6-c7e5-502d-b0cd-6bab9cfc022f
-- title:
--   Unramified
-- statement:
--   Definitions and structural lemmas for Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/Unramified.lean

import Mathlib
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_e5.hex_89.Thm_GroundTheory_GroupCoh_coinvariantsKer_le_ker_norm
import Theorems.hex_31.hex_21.Thm_GroundTheory_GroupCoh_isZero_tateCohomology_neg_one_iff
import Theorems.hex_f1.hex_d4.Thm_GroundTheory_GroupCoh_isZero_tateCohomology_zero_iff_forall
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_e7.hex_cc.Thm_GroundTheory_LocalField_isCyclic_of_unramified
import Theorems.hex_3d.hex_4a.Thm_GroundTheory_LocalField_isUnramified_iff
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_2e.hex_d3.Thm_GroundTheory_LocalField_subsingleton_tateNegOne_iff
import Theorems.hex_98.hex_9c.Thm_GroundTheory_LocalField_subsingleton_tateNegOne_integerUnits
import Theorems.hex_dc.hex_93.Thm_GroundTheory_LocalField_subsingleton_tateZero_iff
import Theorems.hex_8d.hex_95.Thm_GroundTheory_LocalField_subsingleton_tateZero_integerUnits
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_af.hex_81.Thm_GroundTheory_ProfCoh_unitsValuationSES_shortExact
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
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
open CategoryTheory Limits GroundTheory.LocalField ValuativeRel
section Cyclic
variable {G M : Type} [Group G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
theorem isZero_tateCohomology_zero_of_subsingleton (h : Subsingleton (TateZero G M)) :
    IsZero (tateCohomology (Rep.ofMulDistribMulAction G M) 0) := by
  rw [GroundTheory.GroupCoh.isZero_tateCohomology_zero_iff_forall]
  intro x hx
  obtain ⟨y, hy⟩ := (subsingleton_tateZero_iff.1 h) x.toMul fun g =>
    congrArg Additive.toMul (hx g)
  exact ⟨Additive.ofMul y, Additive.toMul.injective
    ((Representation.norm_ofMulDistribMulAction_eq (G := G) (M := M) (Additive.ofMul y)).trans hy)⟩
theorem isZero_tateCohomology_neg_one_of_subsingleton (h : Subsingleton (TateNegOne G M)) :
    IsZero (tateCohomology (Rep.ofMulDistribMulAction G M) (-1)) := by
  rw [GroundTheory.GroupCoh.isZero_tateCohomology_neg_one_iff]
  refine le_antisymm (fun x hx => ?_) (GroundTheory.GroupCoh.coinvariantsKer_le_ker_norm _)
  have hx' : tateNorm G M (Additive.toMul (x : Additive M)) = 1 :=
    (Representation.norm_ofMulDistribMulAction_eq (G := G) (M := M) x).symm.trans
      (congrArg Additive.toMul hx)
  have hmem := (subsingleton_tateNegOne_iff.1 h) _ hx'
  suffices H : ∀ y ∈ augmentation G M,
      Additive.ofMul y ∈ Representation.Coinvariants.ker (Rep.ofMulDistribMulAction G M).ρ from
    H _ hmem
  intro y hy
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨g, z, rfl⟩ := hy
    exact Representation.Coinvariants.sub_mem_ker g (Additive.ofMul z)
  | one => exact Submodule.zero_mem _
  | mul a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | inv a _ ha => exact Submodule.neg_mem _ ha
theorem isZero_groupCohomology_of_subsingleton_tate [IsCyclic G]
    (h0 : Subsingleton (TateZero G M)) (h1 : Subsingleton (TateNegOne G M)) {q : ℕ} (hq : 1 ≤ q) :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction G M) q) := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  set A := Rep.ofMulDistribMulAction G M
  have key : ∀ n : ℕ, IsZero (tateCohomology A (n : ℤ)) ∧ IsZero (tateCohomology A ((n : ℤ) - 1)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨isZero_tateCohomology_zero_of_subsingleton h0,
        isZero_tateCohomology_neg_one_of_subsingleton h1⟩
    | succ n ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have e : ((n + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) + 2 := by push_cast; ring
      rw [e]
      exact ih.2.of_iso (GroundTheory.GroupCoh.tateCohomologyPeriodicIso A hσ _)
  have : NeZero q := ⟨by omega⟩
  exact (key q).1.of_iso ((TateCohomology.isoGroupCohomology q).app A).symm
end Cyclic
section Local
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
theorem isZero_groupCohomology_integerUnits [IsUnramified K L] {q : ℕ} (hq : 1 ≤ q) :
    IsZero (groupCohomology (galIntegerUnitsZ K L) q) := by
  have he := (isUnramified_iff K L).1 inferInstance
  have := isGalois_of_unramified K L he
  have := isCyclic_of_unramified K L he
  exact isZero_groupCohomology_of_subsingleton_tate subsingleton_tateZero_integerUnits
    subsingleton_tateNegOne_integerUnits hq
end Local
section Characters
variable {G : Type} [Group G]
noncomputable def evalCharQZ (σ : G) : (Additive G →+ AddCircle (1 : ℚ)) →+ QZ where
  toFun χ := QZ.toAddCircle.symm (χ (Additive.ofMul σ))
  map_zero' := by simp
  map_add' χ ψ := by simp
end Characters
section Naturality
variable {G G' : Type} [Group G] [Group G'] [Fintype G] [Fintype G'] (ρ : G' →* G)
noncomputable def intMulRes (m : ℤ) : Rep.res ρ (Rep.trivial ℤ G ℤ) ⟶ Rep.trivial ℤ G' ℤ :=
  Rep.ofHom ⟨m • LinearMap.id, fun _ => by
    ext
    rfl⟩
end Naturality
section Invariant
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
noncomputable def h2Valuation :
    groupCohomology (galUnitsZ K L) 2 ⟶ groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2 :=
  (groupCohomology.functor ℤ Gal(L/K) 2).map (unitsValuation K L)
instance isIso_h2Valuation [IsUnramified K L] : IsIso (h2Valuation K L) := by
  have hX := unitsValuationSES_shortExact K L
  have h2 := isZero_groupCohomology_integerUnits K L (q := 2) (by norm_num)
  have h3 := isZero_groupCohomology_integerUnits K L (q := 3) (by norm_num)
  have hm : Mono ((groupCohomology.mapShortComplex₂ (unitsValuationSES K L) 2).g) :=
    (groupCohomology.mapShortComplex₂_exact hX 2).mono_g (h2.eq_of_src _ _)
  have hep : Epi ((groupCohomology.mapShortComplex₃ hX (i := 2) (j := 3) rfl).f) :=
    (groupCohomology.mapShortComplex₃_exact hX (i := 2) (j := 3) rfl).epi_f (h3.eq_of_tgt _ _)
  exact (isIso_iff_mono_and_epi _).2 ⟨hm, hep⟩
noncomputable def h2UnitsIsoInt [IsUnramified K L] :
    groupCohomology (galUnitsZ K L) 2 ≅ groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2 :=
  asIso (h2Valuation K L)
variable [IsUnramified K L]
noncomputable abbrev frob : Gal(L/K) :=
  frobenius K L (IsUnramified.ramificationIndex_eq_one (K := K) (L := L))
noncomputable def unramifiedInv : groupCohomology (galUnitsZ K L) 2 →+ QZ :=
  (evalCharQZ (frob K L)).comp ((GroundTheory.GroupCoh.h2IntAddEquiv Gal(L/K)).toAddMonoidHom.comp
    (h2Valuation K L).hom.toAddMonoidHom)
end Invariant
end GroundTheory.ProfCoh


