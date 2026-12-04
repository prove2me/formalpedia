-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.isIrreducible_restrictedTensorRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:08:08.282408+00:00
-- url     : https://prove2.me/submissions/1b6d0747-4b26-469c-9ad6-f7768e2891c3

import Mathlib
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_a5.hex_c4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Window
import Definitions.hex_45.hex_65.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Irreducible
import Theorems.hex_c8.hex_71.Thm_GroundTheory_Automorphic_RestrictedTensor_tprod_ne_zero
import Theorems.hex_ee.hex_79.Thm_GroundTheory_Automorphic_RestrictedTensor_nontrivial_of_isIrreducible
import Theorems.hex_74.hex_e8.Thm_GroundTheory_Automorphic_RestrictedTensor_isSimpleUnder_heckeOps_box
import Theorems.hex_5d.hex_8c.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_mono
import Theorems.hex_3b.hex_32.Thm_GroundTheory_Automorphic_RestrictedTensor_isIrreducible_of_forall
import Theorems.hex_80.hex_17.Thm_GroundTheory_Automorphic_RestrictedTensor_isOpen_boxSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
variable {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution (hπ : ∀ v, IsAdmissible (π v))
    (hirr : ∀ v, (π v).IsIrreducible) (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
    (hξ0 : ∀ᶠ v in cofinite, ξ v ≠ 0)
    (hgel : ∀ᶠ v in cofinite, ∀ u ∈ fixedVectors (π v) (K v), ∃ c : ℂ, u = c • ξ v) :
    (restrictedTensorRep π ξ hξ).IsIrreducible := by
  classical
  have hπs : ∀ v, IsSmooth (π v) := fun v => (hπ v).1
  have hnt : Nontrivial (restrictedTensor ξ) := by
    have hv : ∀ v, ∃ u : V v, u ≠ 0 := fun v =>
      have := nontrivial_of_isIrreducible (hirr v)
      exists_ne 0
    choose u hu using hv
    set x : ∀ v, V v := fun v => if ξ v ≠ 0 then ξ v else u v
    have hx : IsRestricted ξ x := hξ0.mono fun v h => by simp [x, h]
    have hx0 : ∀ v, x v ≠ 0 := fun v => by
      by_cases h : ξ v = 0
      · simp [x, h, hu v]
      · simp [x, h]
    refine ⟨⟨⟨tprod ℂ x, tprod_mem_restrictedTensor hx⟩, 0, fun h => ?_⟩⟩
    exact tprod_ne_zero hx hx0 (congrArg Subtype.val h)
  refine isIrreducible_of_forall (isSmooth_restrictedTensorRep hπs hξ) fun x y hx0 => ?_
  obtain ⟨A, hAc, hAo, hAK, hAe, hAfix⟩ := exists_boxSubgroup_fixing hπs hξ x.2
  obtain ⟨B, hBc, hBo, hBK, hBe, hBfix⟩ := exists_boxSubgroup_fixing hπs hξ y.2
  set K' : ∀ v, Subgroup (G v) := fun v => A v ⊓ B v
  have hK'c : ∀ v, IsCompact (K' v : Set (G v)) :=
    fun v => (hAc v).inter_right (Subgroup.isClosed_of_isOpen _ (hBo v))
  have hK'o : ∀ v, IsOpen (K' v : Set (G v)) := fun v => (hAo v).inter (hBo v)
  have hK'e : ∀ᶠ v in cofinite, K' v = K v := by
    filter_upwards [hAe, hBe] with v h1 h2
    simp [K', h1, h2]
  have hxK : x ∈ fixedVectors (restrictedTensorRep π ξ hξ) (boxSubgroup K K') :=
    fun g hg => Subtype.ext (hAfix g fun v => (hg v).1)
  have hyK : y ∈ fixedVectors (restrictedTensorRep π ξ hξ) (boxSubgroup K K') :=
    fun g hg => Subtype.ext (hBfix g fun v => (hg v).2)
  refine ⟨boxSubgroup K K', isCompact_boxSubgroup_of_eq hK'c hK'e, isOpen_boxSubgroup hK'o hK'e,
    hxK, hyK, isSimpleUnder_heckeOps_box hπ hirr hξ hgel hK'c hK'o hK'e ?_⟩
  intro h
  have : x ∈ (⊥ : Submodule ℂ (restrictedTensor ξ)) := h ▸ hxK
  exact hx0 ((Submodule.mem_bot ℂ).1 this)
end GroundTheory.Automorphic.RestrictedTensor
