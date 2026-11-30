-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagVB.exists_gen_of_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:33.475209+00:00
-- url     : https://prove2.me/submissions/f733b545-0986-4628-9b59-6644487901a8

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_0f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundle
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagVB
namespace GlobalTheory.CompanionTheory.Ar.FlagVB
theorem _root_.solution {A E : Type} [CommRing A] [IsLocalRing A] [AddCommGroup E] [Module A E]
    {M M' Q : Submodule A E} (hMM : M ≤ M') (hM' : M' ≤ Q ⊔ M) (hd : Disjoint Q M) {m m' : ℕ} (hm : m' = m + 1)
    (bM : Module.Basis (Fin m) A M) (bM' : Module.Basis (Fin m') A M') :
    ∃ e ∈ M', M' = M ⊔ Submodule.span A {e} := by
  classical
  set P : Submodule A E := Q ⊓ M' with hP
  have hPM' : P ≤ M' := inf_le_right
  have hsup : P ⊔ M = M' := by
    apply le_antisymm (sup_le hPM' hMM)
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hM' hx)
    have hyM' : y ∈ M' := by
      have := M'.sub_mem hx (hMM hz)
      simpa using this
    exact Submodule.mem_sup.2 ⟨y, ⟨hy, hyM'⟩, z, hz, rfl⟩
  have hdP : Disjoint P M := hd.mono_left inf_le_left
  let f : (P × M) →ₗ[A] M' := LinearMap.coprod (Submodule.inclusion hPM') (Submodule.inclusion hMM)
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    have h' : (x : E) + (y : E) = 0 := by
      have := congrArg Subtype.val h
      simpa [f] using this
    have hx : (x : E) = -(y : E) := eq_neg_of_add_eq_zero_left h'
    have hxM : (x : E) ∈ M := hx ▸ M.neg_mem y.2
    have hx0 : (x : E) = 0 := (Submodule.disjoint_def.1 hdP) _ x.2 hxM
    have hy0 : (y : E) = 0 := by simpa [hx0] using h'
    ext <;> simp [hx0, hy0]
  have hfsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [← hsup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), by ext; simp [f]⟩
  let g : (P × M) ≃ₗ[A] M' := LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  haveI : Module.Free A M' := Module.Free.of_basis bM'
  haveI : Module.Finite A M' := Module.Finite.of_basis bM'
  haveI : Module.Free A M := Module.Free.of_basis bM
  haveI : Module.Finite A M := Module.Finite.of_basis bM
  haveI : Module.Free A (P × M) := Module.Free.of_equiv g.symm
  haveI : Module.Finite A (P × M) := Module.Finite.equiv g.symm
  haveI : Module.Finite A P := Module.Finite.of_surjective (LinearMap.fst A P M) LinearMap.fst_surjective
  haveI : Module.Projective A P :=
    Module.Projective.of_split (LinearMap.inl A P M) (LinearMap.fst A P M) (by ext; simp)
  haveI : Module.Free A P := Module.free_of_flat_of_isLocalRing
  have hr : Module.finrank A P = 1 := by
    have h1 := g.finrank_eq
    rw [Module.finrank_prod, Module.finrank_eq_card_basis bM, Module.finrank_eq_card_basis bM'] at h1
    simp only [Fintype.card_fin] at h1
    omega
  let c : Module.Basis Unit A P := Module.basisUnique Unit hr
  refine ⟨(c ()).1, hPM' (c ()).2, ?_⟩
  have hPs : P = Submodule.span A {((c ()).1 : E)} := by
    have h := c.span_eq
    have h2 := congrArg (Submodule.map P.subtype) h
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h2
    refine h2.symm.trans ?_
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff, Submodule.subtype_apply, exists_exists_eq_and]
    exact ⟨fun ⟨a, h⟩ => h ▸ rfl, fun h => ⟨(), h.symm⟩⟩
  rw [← hPs, sup_comm, hsup]
end GlobalTheory.CompanionTheory.Ar.FlagVB
