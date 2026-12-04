-- Prove2me | Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
-- name    : GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:48:40.913209+00:00
-- url     : https://prove2.me/theorems/3302a659-b5ed-5982-9797-162d3ac2c30a
-- title:
--   Subgroup
-- statement:
--   Definitions and structural lemmas for Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/Subgroup.lean

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_0b.hex_a1.Thm_GroundTheory_ProfCoh_inv_mul_mem_symm
import Theorems.hex_30.hex_6a.Thm_GroundTheory_ProfCoh_inv_mul_mem_trans
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_62.hex_f5.Thm_GroundTheory_ProfCoh_supSection_spec
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
section Summand
attribute [local instance 2000] Rep.hV2
end Summand
section Coinduction
variable {k : Type u} [CommRing k] (H V : Subgroup G) [hVn : V.Normal] (A : Rep.{u} k H)
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in

noncomputable def coindFixed : Submodule k (Rep.coind H.subtype A) :=
  Representation.invariants ((Rep.coind H.subtype A).ρ.comp V.subtype)
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem coindFixed_le_comap (g : G) :
    coindFixed H V A ≤ (coindFixed H V A).comap ((Rep.coind H.subtype A).ρ g) := by
  intro f hf v
  have hv : g⁻¹ * (v : G) * g ∈ V := by
    have := hVn.conj_mem _ v.2 g⁻¹
    simpa using this
  have h1 : (Rep.coind H.subtype A).ρ (v : G) ((Rep.coind H.subtype A).ρ g f) =
      (Rep.coind H.subtype A).ρ g ((Rep.coind H.subtype A).ρ (g⁻¹ * (v : G) * g) f) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  change (Rep.coind H.subtype A).ρ (v : G) ((Rep.coind H.subtype A).ρ g f) =
    (Rep.coind H.subtype A).ρ g f
  rw [h1]
  congr 1
  exact hf ⟨_, hv⟩
noncomputable abbrev coindFixedRep : Rep.{u} k G :=
  (Rep.coind H.subtype A).subrepresentation (coindFixed H V A) (coindFixed_le_comap H V A)
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] hVn in

noncomputable def coindFixedEval : Rep.res H.subtype (coindFixedRep H V A) ⟶ A :=
  Rep.ofHom ⟨{ toFun := fun m => m.1.1 1
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl },
    fun h => by
      ext m
      change m.1.1 (1 * (h : G)) = A.ρ h (m.1.1 1)
      rw [one_mul]
      simpa using m.1.2 h 1⟩
variable {H V A}
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  hVn in
theorem rho_eq_of_inv_mul_mem (hfix : ∀ h : H, (h : G) ∈ V → ∀ a : A, A.ρ h a = a) {h₁ h₂ : H}
    (h : (h₁ : G)⁻¹ * h₂ ∈ V) (a : A) : A.ρ h₁ a = A.ρ h₂ a := by
  have e : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
  rw [e, map_mul, Module.End.mul_apply, hfix (h₁⁻¹ * h₂) (by simpa using h)]
variable (H V) in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  hVn in
open scoped Classical in

noncomputable def summandFun (a : A) (x : G) : A :=
  if hx : x ∈ H ⊔ V then A.ρ (supSection H V ⟨x, hx⟩) a else 0
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem summandFun_mul_left (hfix : ∀ h : H, (h : G) ∈ V → ∀ a : A, A.ρ h a = a) (a : A)
    (h : H) (x : G) : summandFun H V a ((h : G) * x) = A.ρ h (summandFun H V a x) := by
  have hmem : (h : G) * x ∈ H ⊔ V ↔ x ∈ H ⊔ V :=
    Subgroup.mul_mem_cancel_left _ (le_sup_left (a := H) (b := V) h.2)
  by_cases hx : x ∈ H ⊔ V
  · have hx' : (h : G) * x ∈ H ⊔ V := hmem.2 hx
    simp only [summandFun, dif_pos hx, dif_pos hx']
    rw [← Module.End.mul_apply, ← map_mul]
    apply rho_eq_of_inv_mul_mem hfix
    refine inv_mul_mem_trans (supSection_spec H V ⟨_, hx'⟩) ?_
    have := inv_mul_mem_symm (supSection_spec H V ⟨x, hx⟩)
    simpa [mul_assoc] using this
  · have hx' : (h : G) * x ∉ H ⊔ V := fun h' => hx (hmem.1 h')
    simp only [summandFun, dif_neg hx, dif_neg hx', map_zero]
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem summandFun_mul_right (hfix : ∀ h : H, (h : G) ∈ V → ∀ a : A, A.ρ h a = a) (a : A)
    (k' : H) (x : G) : summandFun H V a (x * k') = summandFun H V (A.ρ k' a) x := by
  have hmem : x * k' ∈ H ⊔ V ↔ x ∈ H ⊔ V :=
    Subgroup.mul_mem_cancel_right _ (le_sup_left (a := H) (b := V) k'.2)
  by_cases hx : x ∈ H ⊔ V
  · have hx' : x * k' ∈ H ⊔ V := hmem.2 hx
    simp only [summandFun, dif_pos hx, dif_pos hx']
    rw [← Module.End.mul_apply, ← map_mul]
    apply rho_eq_of_inv_mul_mem hfix
    refine inv_mul_mem_trans (supSection_spec H V ⟨_, hx'⟩) ?_
    have h1 := inv_mul_mem_symm (supSection_spec H V ⟨x, hx⟩)
    have h2 : (k' : G)⁻¹ * (x⁻¹ * (supSection H V ⟨x, hx⟩ : G)) * k' ∈ V := by
      have := hVn.conj_mem _ h1 (k' : G)⁻¹
      simpa using this
    simpa [mul_assoc] using h2
  · have hx' : x * k' ∉ H ⊔ V := fun h' => hx (hmem.1 h')
    simp only [summandFun, dif_neg hx, dif_neg hx']
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem summandFun_mul_right_of_mem (hfix : ∀ h : H, (h : G) ∈ V → ∀ a : A, A.ρ h a = a)
    (a : A) (v : G) (hv : v ∈ V) (x : G) : summandFun H V a (x * v) = summandFun H V a x := by
  have hmem : x * v ∈ H ⊔ V ↔ x ∈ H ⊔ V :=
    Subgroup.mul_mem_cancel_right _ (le_sup_right (a := H) (b := V) hv)
  by_cases hx : x ∈ H ⊔ V
  · have hx' : x * v ∈ H ⊔ V := hmem.2 hx
    simp only [summandFun, dif_pos hx, dif_pos hx']
    apply rho_eq_of_inv_mul_mem hfix
    refine inv_mul_mem_trans (supSection_spec H V ⟨_, hx'⟩) ?_
    have h1 := inv_mul_mem_symm (supSection_spec H V ⟨x, hx⟩)
    have h2 : v⁻¹ * (x⁻¹ * (supSection H V ⟨x, hx⟩ : G)) ∈ V := V.mul_mem (V.inv_mem hv) h1
    simpa [mul_assoc] using h2
  · have hx' : x * v ∉ H ⊔ V := fun h' => hx (hmem.1 h')
    simp only [summandFun, dif_neg hx, dif_neg hx']
end Coinduction
section Splitting
variable {k : Type u} [CommRing k] {H V : Subgroup G} [hVn : V.Normal] {A : Rep.{u} k H}
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem summandFun_add (a b : A) (x : G) :
    summandFun H V (a + b) x = summandFun H V a x + summandFun H V b x := by
  simp only [summandFun]
  split_ifs <;> simp [map_add]
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem summandFun_smul (r : k) (a : A) (x : G) :
    summandFun H V (r • a) x = r • summandFun H V a x := by
  simp only [summandFun]
  split_ifs <;> simp [map_smul]
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in

noncomputable def summandMap (hfix : ∀ h : H, (h : G) ∈ V → ∀ a : A, A.ρ h a = a) :
    A ⟶ Rep.res H.subtype (coindFixedRep H V A) :=
  Rep.ofHom ⟨{ toFun := fun a => ⟨⟨summandFun H V a, fun h x => summandFun_mul_left hfix a h x⟩,
                  fun v => Subtype.ext (funext fun x => summandFun_mul_right_of_mem hfix a v v.2 x)⟩
               map_add' := fun a b => Subtype.ext (Subtype.ext (funext fun x => summandFun_add a b x))
               map_smul' := fun r a =>
                 Subtype.ext (Subtype.ext (funext fun x => summandFun_smul r a x)) },
    fun h => LinearMap.ext fun a => Subtype.ext (Subtype.ext (funext fun x =>
      (summandFun_mul_right hfix a h x).symm))⟩
end Splitting
section Main
attribute [local instance 2000] Rep.hV2
end Main
end GroundTheory.ProfCoh


