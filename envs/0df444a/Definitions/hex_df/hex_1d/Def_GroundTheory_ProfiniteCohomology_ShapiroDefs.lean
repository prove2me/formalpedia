-- Prove2me | Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
-- name    : GroundTheory_ProfiniteCohomology_ShapiroDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:58:53.985085+00:00
-- url     : https://prove2.me/theorems/df1d51af-e4fe-5a23-a3b2-abe6eeb918ac
-- title:
--   Shapiro Defs
-- statement:
--   Definitions and structural lemmas for Shapiro Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
section Maps
variable (U : Subgroup G)
noncomputable def coindEvalOne (B : Rep.{u} k U) :
    Rep.res U.subtype (Rep.coind U.subtype B) ⟶ B :=
  Rep.ofHom ⟨(LinearMap.proj (1 : G)).comp (Representation.coindV U.subtype B.ρ).subtype,
    fun u => by
      ext f
      change f.1 (1 * (u : G)) = B.ρ u (f.1 1)
      rw [one_mul]
      simpa using f.2 u 1⟩
@[simp]
theorem coindEvalOne_hom_apply (B : Rep.{u} k U) (f : Rep.coind U.subtype B) :
    (coindEvalOne U B).hom f = f.1 1 :=
  rfl
noncomputable def coindUnit (A : Rep.{u} k G) :
    A ⟶ Rep.coind U.subtype (Rep.res U.subtype A) :=
  Rep.resCoindToHom U.subtype A (Rep.res U.subtype A) (𝟙 _)
@[simp]
theorem coindUnit_hom_apply (A : Rep.{u} k G) (a : A) (x : G) :
    ((coindUnit U A).hom a).1 x = A.ρ x a :=
  rfl
section Trace
variable (A : Rep.{u} k G)
noncomputable def coindTraceTerm (c : G ⧸ U) :
    Rep.coind U.subtype (Rep.res U.subtype A) →ₗ[k] A :=
  A.ρ c.out ∘ₗ (LinearMap.proj c.out⁻¹).comp
    (Representation.coindV U.subtype (Rep.res U.subtype A).ρ).subtype
theorem coindTraceTerm_apply (f : Rep.coind U.subtype (Rep.res U.subtype A)) (x : G) :
    coindTraceTerm U A (x : G ⧸ U) f = A.ρ x (f.1 x⁻¹) := by
  change A.ρ (x : G ⧸ U).out (f.1 (x : G ⧸ U).out⁻¹) = A.ρ x (f.1 x⁻¹)
  obtain ⟨u, hu⟩ : ∃ u : U, (x : G ⧸ U).out = x * u := by
    have h := QuotientGroup.mk_out_eq_mul U x
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu⟩
  rw [hu]
  have h1 : (x * (u : G))⁻¹ = U.subtype u⁻¹ * x⁻¹ := by simp
  rw [h1, f.2 u⁻¹ x⁻¹]
  change A.ρ (x * u) (A.ρ (u⁻¹ : U) (f.1 x⁻¹)) = _
  rw [← Module.End.mul_apply, ← map_mul]
  simp
variable [U.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
noncomputable def coindTrace : Rep.coind U.subtype (Rep.res U.subtype A) ⟶ A :=
  Rep.ofHom ⟨∑ c : G ⧸ U, coindTraceTerm U A c, fun g => by
    ext f
    change (∑ c : G ⧸ U, coindTraceTerm U A c) ((Rep.coind U.subtype (Rep.res U.subtype A)).ρ g f) =
      A.ρ g ((∑ c : G ⧸ U, coindTraceTerm U A c) f)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun c => ?_).symm
    induction c using QuotientGroup.induction_on with
    | H x =>
      simp only [MulAction.toPerm_apply, MulAction.Quotient.smul_mk]
      rw [coindTraceTerm_apply, coindTraceTerm_apply]
      change A.ρ g (A.ρ x (f.1 x⁻¹)) = A.ρ (g * x) (f.1 ((g * x)⁻¹ * g))
      rw [← Module.End.mul_apply, ← map_mul]
      simp [mul_inv_rev, mul_assoc]⟩
end Trace
end Maps
variable [TopologicalSpace G] [IsTopologicalGroup G]
section Discrete
variable (U : OpenSubgroup G) (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B]
theorem isLocallyConstant_coind (f : Rep.coind (U : Subgroup G).subtype B) :
    IsLocallyConstant (f.1 : G → B) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  set S : Set G := Subtype.val '' (stabilizer B.ρ (f.1 x) : Set (U : Subgroup G))
  have hS : IsOpen S :=
    IsOpen.isOpenMap_subtype_val (s := (U : Set G)) U.isOpen _ (isOpen_stabilizer B (f.1 x))
  have h1 : S ∈ 𝓝 (1 : G) := hS.mem_nhds ⟨1, (stabilizer B.ρ (f.1 x)).one_mem, rfl⟩
  have hc : Continuous fun y : G => y * x⁻¹ := continuous_id.mul continuous_const
  have h2 : ∀ᶠ y in 𝓝 x, y * x⁻¹ ∈ S := hc.continuousAt.preimage_mem_nhds (by simpa using h1)
  filter_upwards [h2] with y hy
  obtain ⟨u, hu, huy⟩ := hy
  have hy' : y = (U : Subgroup G).subtype u * x := by
    simp only [Subgroup.subtype_apply, huy, inv_mul_cancel_right]
  rw [hy', f.2 u x]
  exact (mem_stabilizer _ _ _).1 hu
noncomputable def coindToLocallyConstant (f : Rep.coind (U : Subgroup G).subtype B) :
    LocallyConstant G B :=
  ⟨f.1, isLocallyConstant_coind U B f⟩
instance isDiscreteRep_coind [CompactSpace G] :
    IsDiscreteRep (Rep.coind (U : Subgroup G).subtype B) :=
  ⟨fun f => Subgroup.isOpen_of_mem_nhds (g := 1) _ <|
    Filter.mem_of_superset (eventually_forall_mul_eq (coindToLocallyConstant U B f))
      fun g (hg : ∀ x, f.1 (x * g) = f.1 x) => Subtype.ext (funext fun x => hg x)⟩
instance finiteIndex_openSubgroup [CompactSpace G] (U : OpenSubgroup G) :
    (U : Subgroup G).FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient
instance compactSpace_openSubgroup [CompactSpace G] (U : OpenSubgroup G) :
    CompactSpace (U : Subgroup G) :=
  isCompact_iff_compactSpace.mp (U.isClosed.isCompact)
end Discrete
section Shapiro
variable [CompactSpace G] (U : OpenSubgroup G) (B : Rep.{u} k (U : Subgroup G)) [IsDiscreteRep B]
noncomputable def shapiroMap (n : ℕ) :
    cohomology (Rep.coind (U : Subgroup G).subtype B) n ⟶ cohomology B n :=
  cohomologyMapAlong (U : Subgroup G).subtype (continuous_subgroup_subtype _)
    (coindEvalOne (U : Subgroup G) B) n
end Shapiro
end GroundTheory.ProfCoh


