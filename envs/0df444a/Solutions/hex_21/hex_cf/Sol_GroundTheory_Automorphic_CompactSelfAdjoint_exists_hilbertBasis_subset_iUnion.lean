-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactSelfAdjoint.exists_hilbertBasis_subset_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T00:43:50.688151+00:00
-- url     : https://prove2.me/submissions/82f1a8a5-c03a-4089-8fe9-48476493388c

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactSelfAdjoint
open Module End Submodule Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
variable [CompleteSpace E]
namespace GroundTheory.Automorphic.CompactSelfAdjoint
theorem _root_.solution {α : Type*} (W : α → Submodule 𝕜 E)
    (hW : OrthogonalFamily 𝕜 (fun a => W a) fun a => (W a).subtypeₗᵢ)
    (hc : ∀ a, IsClosed (W a : Set E)) (hbot : (⨆ a, W a)ᗮ = ⊥) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E), ⇑b = ((↑) : s → E) ∧ s ⊆ ⋃ a, (W a : Set E) := by
  classical
  have : ∀ a, CompleteSpace (W a) := fun a =>
    completeSpace_coe_iff_isComplete.2 (hc a).isComplete
  choose w b hb using fun a => exists_hilbertBasis 𝕜 (W a)
  let v : (Σ a, w a) → E := fun p => ((p.2 : W p.1) : E)
  have hv : Orthonormal 𝕜 v :=
    hW.orthonormal_sigma_orthonormal (v_family := fun a => ((↑) : w a → W a))
      (fun a => by rw [← hb a]; exact (b a).orthonormal)
  have hkey : ∀ a, (W a : Set E) ⊆ closure (span 𝕜 (Set.range v) : Set E) := by
    intro a y hy
    let y' : W a := ⟨y, hy⟩
    have h := (W a).subtypeL.hasSum ((b a).hasSum_repr y')
    refine mem_closure_of_tendsto h (Eventually.of_forall fun t => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    simp only [map_smul]
    refine Submodule.smul_mem _ _ (subset_span ⟨⟨a, i⟩, ?_⟩)
    simp [v, hb a]
  have hle : (⨆ a, W a) ≤ (span 𝕜 (Set.range v))ᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, iSup_le_iff]
    intro a y hy
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hkey a hy
  have hspan : (span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← hbot, ← Submodule.triorthogonal_eq_orthogonal]
    exact Submodule.orthogonal_le hle
  have hinj : Function.Injective v := hv.linearIndependent.injective
  have hv' : Orthonormal 𝕜 ((↑) : Set.range v → E) := (orthonormal_subtype_range hinj).2 hv
  have hspan' : (span 𝕜 (Set.range ((↑) : Set.range v → E)))ᗮ = ⊥ := by
    rwa [Subtype.range_coe]
  refine ⟨Set.range v, HilbertBasis.mkOfOrthogonalEqBot hv' hspan',
    HilbertBasis.coe_mkOfOrthogonalEqBot hv' hspan', ?_⟩
  rintro _ ⟨p, rfl⟩
  exact Set.mem_iUnion.2 ⟨p.1, (p.2 : W p.1).2⟩
end GroundTheory.Automorphic.CompactSelfAdjoint
