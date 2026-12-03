-- Prove2me | Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T23:45:47.447148+00:00
-- url     : https://prove2.me/theorems/92323bc2-ed04-5c51-8828-4b893230799f
-- title:
--   Base Reverse
-- statement:
--   Definitions and structural lemmas for Base Reverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_ec.hex_7b.Thm_GroundTheory_ProfCoh_cartierDualZModIso_hom
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_fc.hex_92.Thm_GroundTheory_ProfCoh_coe_mackeyOpenSubgroup
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8c.hex_51.Thm_GroundTheory_ProfCoh_compactCohomologyMap_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_ea.hex_82.Thm_GroundTheory_ProfCoh_pairingHom_tmul
import Theorems.hex_1e.hex_0c.Thm_GroundTheory_ProfCoh_partialProd_comp_monoidHom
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
section Twisted
variable {k : Type u} [CommRing k] {M N P M' N' : CochainComplex (ModuleCat.{u} k) ℕ}
end Twisted
section Reverse
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem continuous_revInv (n : ℕ) : Continuous fun x : Fin n → G => revInv x :=
  continuous_pi fun i => (continuous_apply i.rev).inv
variable (A : Rep.{u} k G) [IsDiscreteRep A]
theorem isLocallyConstant_revCochain {n : ℕ} {f : (Fin n → G) → A} (hf : IsLocallyConstant f) :
    IsLocallyConstant (revCochain n f) :=
  (isLocallyConstant_ρ_apply A ((continuous_apply (Fin.last n)).comp (continuous_partialProd n))
    (hf.comp_continuous (continuous_revInv n))).comp ((-1 : k) ^ triangle n • ·)
noncomputable def revLinear (n : ℕ) : locallyConstantCochains A n →ₗ[k] locallyConstantCochains A n :=
  (revₗ A n).restrict fun _ hf => isLocallyConstant_revCochain A hf
noncomputable def revLC : cochainsComplex A ⟶ cochainsComplex A where
  f n := ModuleCat.ofHom (revLinear A n)
  comm' i j (hij : i + 1 = j) := by
    subst hij
    rw [cochainsComplex_d]
    ext x : 2
    apply Subtype.ext
    exact d_revCochain i x.1
variable {A}
theorem revLC_comp_cochainsMapAlong {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →* G) (hφ : Continuous φ) {B : Rep.{u} k H} [IsDiscreteRep B] (f : Rep.res φ A ⟶ B) :
    revLC A ≫ cochainsMapAlong φ hφ f = cochainsMapAlong φ hφ f ≫ revLC B := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  apply cochainOf_injective
  funext h
  change f.hom (revCochain (A := A) n (cochainOf A x) (⇑φ ∘ h)) =
    revCochain (A := B) n (fun h' => f.hom (cochainOf A x (⇑φ ∘ h'))) h
  rw [revCochain_apply, revCochain_apply, map_smul]
  congr 1
  have e1 : Fin.partialProd (⇑φ ∘ h) (Fin.last n) = φ (Fin.partialProd h (Fin.last n)) :=
    partialProd_comp_monoidHom φ h (Fin.last n)
  have e2 : revInv (⇑φ ∘ h) = ⇑φ ∘ revInv h := by
    funext i
    simp [revInv_apply]
  rw [e1, e2]
  exact Rep.hom_comm_apply f _ _
end Reverse
section Homotopy
variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}
variable (A) in

def revHtpyOne (f : (Fin 1 → G) → A) : (Fin 0 → G) → A :=
  fun _ => f ![1]
variable (A) in

def revHtpyTwo (x : (Fin 2 → G) → A) : (Fin 1 → G) → A :=
  fun g => -x ![g 0, (g 0)⁻¹] - A.ρ (g 0) (x ![1, 1])
end Homotopy
section Identity
variable {k : Type u} [CommRing k]
end Identity
section LocallyConstant
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} [IsDiscreteRep A]
omit [IsTopologicalGroup G] [IsDiscreteRep A] in
theorem isLocallyConstant_revHtpyOne (f : (Fin 1 → G) → A) : IsLocallyConstant (revHtpyOne A f) :=
  IsLocallyConstant.const _
theorem continuous_vec_inv : Continuous fun g : Fin 1 → G => (![g 0, (g 0)⁻¹] : Fin 2 → G) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 0).inv
omit [IsTopologicalGroup G] in
theorem isLocallyConstant_revHtpyTwo [IsTopologicalGroup G] {x : (Fin 2 → G) → A} (hx : IsLocallyConstant x) :
    IsLocallyConstant (revHtpyTwo A x) := by
  have h1 : IsLocallyConstant fun g : Fin 1 → G => x ![g 0, (g 0)⁻¹] :=
    hx.comp_continuous continuous_vec_inv
  have h2 : IsLocallyConstant fun g : Fin 1 → G => A.ρ (g 0) (x ![1, 1]) :=
    isLocallyConstant_ρ_apply A (continuous_apply 0) (IsLocallyConstant.const _)
  exact (h1.comp Neg.neg).comp₂ h2 (· - ·)
noncomputable def revHtpyOneLC (x : (cochainsComplex A).X 1) : (cochainsComplex A).X 0 :=
  mkCochain A (revHtpyOne A (cochainOf A x)) (isLocallyConstant_revHtpyOne _)
noncomputable def revHtpyTwoLC (x : (cochainsComplex A).X 2) : (cochainsComplex A).X 1 :=
  mkCochain A (revHtpyTwo A (cochainOf A x)) (isLocallyConstant_revHtpyTwo (isLocallyConstant_cochainOf x))
end LocallyConstant
section Naturality
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} [IsDiscreteRep A] {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ψ : H →* G) (hψ : Continuous ψ) {B : Rep.{u} k H} [IsDiscreteRep B] (f : Rep.res ψ A ⟶ B)
end Naturality
section Cone
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
theorem localRes_comp_piMap_revLC :
    localRes φ A Aᵥ a ≫ piMap (fun v => revLC (Aᵥ v)) = revLC A ≫ localRes φ A Aᵥ a := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun v => ?_)
  exact (congrArg (fun F => (F.f n).hom x)
    (revLC_comp_cochainsMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (a v))).symm
noncomputable def revCone : compactCochains φ A Aᵥ a ⟶ compactCochains φ A Aᵥ a :=
  mappingCoconeNat.map (revLC A) (piMap fun v => revLC (Aᵥ v)) (localRes_comp_piMap_revLC φ A Aᵥ a)
end Cone
section ConeElements
variable {k : Type u} [CommRing k] {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)
noncomputable def coconeMkSucc {n : ℕ} (x : K.X (n + 1)) (y : L.X n) : (mappingCoconeNat f).X (n + 1) :=
  ((x, shiftNegOneSucc L n y) : K.X (n + 1) × shiftNegOneX L (n + 1))
noncomputable def coconeMkZero (x : K.X 0) : (mappingCoconeNat f).X 0 :=
  ((x, 0) : K.X 0 × shiftNegOneX L 0)
noncomputable def coconeFst {n : ℕ} (p : (mappingCoconeNat f).X n) : K.X n :=
  (p : K.X n × shiftNegOneX L n).1
noncomputable def coconeSndSucc {n : ℕ} (p : (mappingCoconeNat f).X (n + 1)) : L.X n :=
  (p : K.X (n + 1) × shiftNegOneX L (n + 1)).2
end ConeElements
section ConeIdentity
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
noncomputable def compactMkSucc {n : ℕ} (x : (cochainsComplex A).X (n + 1))
    (y : (piComplex fun v => cochainsComplex (Aᵥ v)).X n) : (compactCochains φ A Aᵥ a).X (n + 1) :=
  coconeMkSucc (localRes φ A Aᵥ a) x y
noncomputable def compactMkZero (x : (cochainsComplex A).X 0) : (compactCochains φ A Aᵥ a).X 0 :=
  coconeMkZero (localRes φ A Aᵥ a) x
end ConeIdentity
section ConeIdentity2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
noncomputable def piRevHtpyOne (y : (piComplex fun v => cochainsComplex (Aᵥ v)).X 1) :
    (piComplex fun v => cochainsComplex (Aᵥ v)).X 0 :=
  fun v => revHtpyOneLC (y v)
end ConeIdentity2
section CupReverse
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C] in

noncomputable abbrev resPairingAlong {H : Type u} [Group H] (ψ : H →* G) (μ : A ⊗ B ⟶ C) :
    Rep.res ψ A ⊗ Rep.res ψ B ⟶ Rep.res ψ C :=
  (Rep.resFunctor ψ).map μ
end CupReverse
section Main
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
noncomputable def compactCupRightRes (μ : B ⊗ A ⟶ C) {r s n : ℕ} (h : r + s = n) :
    cohomology B r →ₗ[k] compactCohomologyRes φ A s →ₗ[k] compactCohomologyRes φ C n :=
  compactCupRight (Bᵥ := fun v => Rep.res (φ v).toMonoidHom A) (b := fun _ => 𝟙 _)
    (Cᵥ := fun v => Rep.res (φ v).toMonoidHom C) (c := fun _ => 𝟙 _) φ μ
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map μ)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom μ) h
noncomputable abbrev compactCupLeibnizRes (μ : A ⊗ B ⟶ C) :
    LeibnizPairing (compactCochains φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _))
      (cochainsComplex B) (compactCochains φ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _)) :=
  compactCupLeibniz (Aᵥ := fun v => Rep.res (φ v).toMonoidHom A) (a := fun _ => 𝟙 _)
    (Cᵥ := fun v => Rep.res (φ v).toMonoidHom C) (c := fun _ => 𝟙 _) φ μ
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map μ)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom μ)
noncomputable abbrev compactCupRightLeibnizRes (μ : B ⊗ A ⟶ C) :
    LeibnizPairing (cochainsComplex B)
      (compactCochains φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _))
      (compactCochains φ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _)) :=
  compactCupRightLeibniz (Bᵥ := fun v => Rep.res (φ v).toMonoidHom A) (b := fun _ => 𝟙 _)
    (Cᵥ := fun v => Rep.res (φ v).toMonoidHom C) (c := fun _ => 𝟙 _) φ μ
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map μ)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom μ)
end Main
section Theorem
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
end Theorem
end GroundTheory.ProfCoh


