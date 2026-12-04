-- Prove2me | Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
-- name    : GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:31:19.714806+00:00
-- url     : https://prove2.me/theorems/292e3285-823e-5f79-b2ee-22e24af0e1d4
-- title:
--   Pt Compact Dual Map Eq Zero Of Pt Compact To Global Eq Zero
-- statement:
--   Definitions and structural lemmas for Pt Compact Dual Map Eq Zero Of Pt Compact To Global Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_fc.hex_92.Thm_GroundTheory_ProfCoh_coe_mackeyOpenSubgroup
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8c.hex_51.Thm_GroundTheory_ProfCoh_compactCohomologyMap_id
import Theorems.hex_5c.hex_e0.Thm_GroundTheory_ProfCoh_compactCohomology_exact_compact
import Theorems.hex_85.hex_e1.Thm_GroundTheory_ProfCoh_compactCohomology_exact_global
import Theorems.hex_b5.hex_e9.Thm_GroundTheory_ProfCoh_compactCup_localToCompact
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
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
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_b9.hex_c9.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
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
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cartierDualZModIso_hom
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_mackeyOpenSubgroup
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.compactCohomologyMap_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mackeyProj_hom_apply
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
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
attribute [local simp] P2M_GroundTheory_ProfCoh_cochainOf_cocycle__unitCocycle_db435cfbb943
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
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
section Sequence
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M]
abbrev ptGlobalToLocal (r : ℕ) :=
  globalToLocal φ M (fun v => Rep.res (φ v).toMonoidHom M) (fun _ => 𝟙 _) r
abbrev ptCompactToGlobal (r : ℕ) :=
  compactToGlobal φ M (fun v => Rep.res (φ v).toMonoidHom M) (fun _ => 𝟙 _) r
abbrev ptLocalToCompact (r : ℕ) :=
  localToCompact φ M (fun v => Rep.res (φ v).toMonoidHom M) (fun _ => 𝟙 _) r
def ptRes (v : ι) (r : ℕ) : cohomology M r →+ cohomology (Rep.res (φ v).toMonoidHom M) r :=
  (cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) r).hom.toAddMonoidHom
theorem ptGlobalToLocal_apply (r : ℕ) (x : cohomology M r) (v : ι) :
    (ptGlobalToLocal φ M r).hom x v = ptRes φ M v r x :=
  rfl
theorem ptExact_global (r : ℕ) :
    Function.Exact (ptCompactToGlobal φ M r).hom (ptGlobalToLocal φ M r).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (compactCohomology_exact_global φ M _ (fun _ => 𝟙 _) r)
theorem ptExact_compact (r : ℕ) :
    Function.Exact (ptLocalToCompact φ M r).hom (ptCompactToGlobal φ M (r + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (compactCohomology_exact_compact φ M _ (fun _ => 𝟙 _) r)
def ptSha (r : ℕ) : AddSubgroup (cohomology M r) :=
  (ptGlobalToLocal φ M r).hom.toAddMonoidHom.ker
theorem mem_ptSha {r : ℕ} (x : cohomology M r) :
    x ∈ ptSha φ M r ↔ (ptGlobalToLocal φ M r).hom x = 0 :=
  AddMonoidHom.mem_ker
theorem ptRes_eq_zero_of_mem_ptSha {r : ℕ} {x : cohomology M r} (hx : x ∈ ptSha φ M r) (v : ι) :
    ptRes φ M v r x = 0 := by
  rw [← ptGlobalToLocal_apply, (mem_ptSha φ M x).1 hx]
  rfl
theorem ptCompactToGlobal_mem_ptSha {r : ℕ} (x : compactCohomologyRes φ M r) :
    (ptCompactToGlobal φ M r).hom x ∈ ptSha φ M r :=
  (mem_ptSha φ M _).2 ((ptExact_global φ M r _).2 ⟨x, rfl⟩)
theorem exists_ptCompactToGlobal_eq_of_mem_ptSha {r : ℕ} {x : cohomology M r}
    (hx : x ∈ ptSha φ M r) : ∃ y : compactCohomologyRes φ M r, (ptCompactToGlobal φ M r).hom y = x :=
  (ptExact_global φ M r x).1 ((mem_ptSha φ M x).1 hx)
theorem exists_ptLocalToCompact_eq_of_ptCompactToGlobal_eq_zero {r : ℕ}
    {x : compactCohomologyRes φ M (r + 1)} (hx : (ptCompactToGlobal φ M (r + 1)).hom x = 0) :
    ∃ ξ : ∀ v, cohomology (Rep.res (φ v).toMonoidHom M) r, (ptLocalToCompact φ M r).hom ξ = x :=
  (ptExact_compact φ M r x).1 hx
end Sequence
section Pairings
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
instance isDiscreteRep_res_dualRep_of_finite {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (ψ : K →ₜ* G) : IsDiscreteRep (Rep.res ψ.toMonoidHom (dualRep D M)) :=
  have : IsDiscreteRep (dualRep D M) := isDiscreteRep_dualRep D M
  isDiscreteRep_res_toMonoidHom ψ (dualRep D M)
abbrev ptLocalEval (v : ι) :
    Rep.res (φ v).toMonoidHom M ⊗ Rep.res (φ v).toMonoidHom (dualRep D M) ⟶
      Rep.res (φ v).toMonoidHom D :=
  (Rep.resFunctor (φ v).toMonoidHom).map (evalPairing D M)
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
def ptLocalPairing (v : ι) {r s : ℕ} (h : r + s = 2) :
    cohomology (Rep.res (φ v).toMonoidHom M) r →+
      cohomology (Rep.res (φ v).toMonoidHom (dualRep D M)) s →+ QZ :=
  (AddMonoidHom.compHom (inv v)).comp (bilinAddHom (cupPairing (ptLocalEval φ D M v) h))
def ptLocalDualMap [Fintype ι] {r s : ℕ} (h : r + s = 2) :
    (∀ v, cohomology (Rep.res (φ v).toMonoidHom M) r) →+
      (cohomology (dualRep D M) s →+ QZ) where
  toFun ξ := ∑ v, (ptLocalPairing φ D M inv v h (ξ v)).comp (ptRes φ (dualRep D M) v s)
  map_zero' := AddMonoidHom.ext fun y => by
    rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.zero_apply]
    exact Finset.sum_eq_zero fun v _ => DFunLike.congr_fun ((ptLocalPairing φ D M inv v h).map_zero) _
  map_add' ξ ξ' := AddMonoidHom.ext fun y => by
    rw [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply,
      AddMonoidHom.finsetSum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ =>
      DFunLike.congr_fun ((ptLocalPairing φ D M inv v h).map_add (ξ v) (ξ' v)) _
variable {n : ℕ} (t : compactCohomologyRes φ D 3 →+ ZMod n)
def ptCompactDualMap {r s : ℕ} (h : r + s = 3) :
    compactCohomologyRes φ M r →+ (cohomology (dualRep D M) s →+ QZ) :=
  (AddMonoidHom.compHom ((zmodToQZ n).comp t)).comp
    (bilinAddHom (compactCupRes φ (evalPairing D M) h))
theorem ptCompactDualMap_apply {r s : ℕ} (h : r + s = 3) (x : compactCohomologyRes φ M r)
    (y : cohomology (dualRep D M) s) :
    ptCompactDualMap φ D M t h x y = zmodToQZ n (t (compactCupRes φ (evalPairing D M) h x y)) :=
  rfl
theorem compactCupRes_ptLocalToCompact {r s : ℕ} (h : r + s = 2) (h' : r + 1 + s = 3)
    (ξ : ∀ v, cohomology (Rep.res (φ v).toMonoidHom M) r) (y : cohomology (dualRep D M) s) :
    compactCupRes φ (evalPairing D M) h' ((ptLocalToCompact φ M r).hom ξ) y =
      (localToCompact φ D _ (fun _ => 𝟙 _) 2).hom
        (fun v => cupPairing (ptLocalEval φ D M v) h (ξ v) (ptRes φ (dualRep D M) v s y)) :=
  compactCup_localToCompact φ (evalPairing D M) _ _ h h' ξ y
theorem ptCompactDualMap_eq_zero_of_ptCompactToGlobal_eq_zero {x : compactCohomologyRes φ M 1}
    (hx : (ptCompactToGlobal φ M 1).hom x = 0) {y : cohomology (dualRep D M) 2}
    (hy : y ∈ ptSha φ (dualRep D M) 2) :
    ptCompactDualMap φ D M t (show 1 + 2 = 3 from rfl) x y = 0 := by
  obtain ⟨ξ, rfl⟩ := exists_ptLocalToCompact_eq_of_ptCompactToGlobal_eq_zero φ M (r := 0) hx
  have h0 : (fun v => cupPairing (ptLocalEval φ D M v) (show 0 + 2 = 2 from rfl) (ξ v)
      (ptRes φ (dualRep D M) v 2 y)) = 0 := by
    funext v
    rw [ptRes_eq_zero_of_mem_ptSha φ (dualRep D M) hy v]
    exact map_zero _
  rw [ptCompactDualMap_apply, compactCupRes_ptLocalToCompact φ D M (show 0 + 2 = 2 from rfl), h0,
    map_zero, map_zero, map_zero]
def ptShaLift (x : ptSha φ M 1) : compactCohomologyRes φ M 1 :=
  (exists_ptCompactToGlobal_eq_of_mem_ptSha φ M x.2).choose
omit [Finite M] in
theorem ptCompactToGlobal_ptShaLift (x : ptSha φ M 1) :
    (ptCompactToGlobal φ M 1).hom (ptShaLift φ M x) = x :=
  (exists_ptCompactToGlobal_eq_of_mem_ptSha φ M x.2).choose_spec
def ptShaPairing : ptSha φ M 1 →+ ptSha φ (dualRep D M) 2 →+ QZ where
  toFun x := (ptCompactDualMap φ D M t (show 1 + 2 = 3 from rfl) (ptShaLift φ M x)).comp
    (ptSha φ (dualRep D M) 2).subtype
  map_zero' := by
    refine AddMonoidHom.ext fun y => ?_
    refine ptCompactDualMap_eq_zero_of_ptCompactToGlobal_eq_zero φ D M t ?_ y.2
    rw [ptCompactToGlobal_ptShaLift]
    rfl
  map_add' x x' := by
    refine AddMonoidHom.ext fun y => ?_
    have hz := ptCompactDualMap_eq_zero_of_ptCompactToGlobal_eq_zero φ D M t
      (x := ptShaLift φ M (x + x') - ptShaLift φ M x - ptShaLift φ M x') ?_ y.2
    · rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, sub_sub,
        sub_eq_zero] at hz
      simpa using hz
    · rw [map_sub, map_sub, ptCompactToGlobal_ptShaLift, ptCompactToGlobal_ptShaLift,
        ptCompactToGlobal_ptShaLift]
      simp
end Pairings
end GroundTheory.ProfCoh


