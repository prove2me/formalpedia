-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.finiteDimensional_of_compactSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:12.698367+00:00
-- url     : https://prove2.me/submissions/37314e07-303c-4e45-b0fc-2a5fef8ef00f

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_SchurOrthogonality_span_orbit_eq_top
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_a6.hex_fc.Thm_GroundTheory_Automorphic_isSmooth_iff_forall_exists
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [CompactSpace (G ⧸ Z)] (hπs : IsSmooth π)
    [π.IsIrreducible] (hZ : ∀ z ∈ Z, ∃ c : ℂ, ∀ v, π z v = c • v) : FiniteDimensional ℂ V := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  obtain ⟨K, -, hKo, hvK⟩ := (isSmooth_iff_forall_exists π).1 hπs v
  let U : G → Set (G ⧸ Z) := fun g => QuotientGroup.mk '' ((fun k => g * k) '' (K : Set G))
  have hUo : ∀ g, IsOpen (U g) := fun g =>
    QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_left g _ hKo)
  have hcover : (univ : Set (G ⧸ Z)) ⊆ ⋃ g, U g := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact mem_iUnion.2 ⟨g, g, ⟨1, K.one_mem, mul_one g⟩, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hcover
  set S := Submodule.span ℂ (range fun g : t => π (g : G) v)
  have hmem : ∀ g, π g v ∈ S := by
    intro g
    obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.1 (ht (mem_univ (g : G ⧸ Z)))
    obtain ⟨_, ⟨k, hk, rfl⟩, hkg⟩ := hgi
    have hz : (i * k)⁻¹ * g ∈ Z := QuotientGroup.eq.1 hkg
    obtain ⟨c, hc⟩ := hZ _ hz
    have hg : g = i * k * ((i * k)⁻¹ * g) := by group
    have hkv : π k v = v := mem_fixedVectors.1 hvK k hk
    rw [hg, map_mul, Module.End.mul_apply, hc, map_smul, map_mul, Module.End.mul_apply, hkv]
    exact S.smul_mem c (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have htop : (⊤ : Submodule ℂ V) ≤ S := by
    rw [← span_orbit_eq_top (π := π) hv, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hmem g
  have hfg : S.FG := Submodule.fg_span (finite_range _)
  exact Module.finite_def.2 (top_le_iff.1 htop ▸ hfg)
end GroundTheory.Automorphic.SchurOrthogonality
