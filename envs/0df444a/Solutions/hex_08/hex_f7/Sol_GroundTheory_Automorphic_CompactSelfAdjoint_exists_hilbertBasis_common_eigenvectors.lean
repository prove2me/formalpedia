-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactSelfAdjoint.exists_hilbertBasis_common_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:05:01.961529+00:00
-- url     : https://prove2.me/submissions/101d1dce-1708-4642-a1ea-be179057323c

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Theorems.hex_dc.hex_3b.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_isClosed_eigenspace
import Theorems.hex_21.hex_cf.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_exists_hilbertBasis_subset_iUnion
import Theorems.hex_04.hex_73.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_exists_real_of_hasEigenvalue
import Theorems.hex_2c.hex_58.Thm_GroundTheory_Automorphic_CompactSelfAdjoint_orthogonal_iSup_iInf_eigenspaces_eq_bot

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
theorem _root_.solution {ι : Type*} (T : ι → E →L[𝕜] E)
    (hT : ∀ i, IsCompactOperator (T i)) (hT' : ∀ i, IsSelfAdjoint (T i))
    (hC : ∀ i j, Commute (T i) (T j)) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E), ⇑b = ((↑) : s → E) ∧
      ∀ v ∈ s, ∀ i, ∃ μ : ℝ, T i v = (μ : 𝕜) • v := by
  have hS : ∀ i, (T i : E →ₗ[𝕜] E).IsSymmetric := fun i =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hT' i)
  let J : (ι → 𝕜) → Submodule 𝕜 E := fun χ => ⨅ i, eigenspace (T i : E →ₗ[𝕜] E) (χ i)
  have hJo : OrthogonalFamily 𝕜 (fun χ => J χ) fun χ => (J χ).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (T := fun i => (T i : E →ₗ[𝕜] E)) hS
  have hJc : ∀ χ, IsClosed (J χ : Set E) := fun χ => by
    simp only [J, Submodule.coe_iInf]
    exact isClosed_iInter fun i => isClosed_eigenspace (T i) (χ i)
  obtain ⟨s, b, hb, hs⟩ := exists_hilbertBasis_subset_iUnion J hJo hJc
    (orthogonal_iSup_iInf_eigenspaces_eq_bot T hT hS hC)
  refine ⟨s, b, hb, fun v hv i => ?_⟩
  obtain ⟨χ, hχ⟩ := Set.mem_iUnion.1 (hs hv)
  have hmem : v ∈ eigenspace (T i : E →ₗ[𝕜] E) (χ i) := (Submodule.mem_iInf _).1 hχ i
  have hv0 : v ≠ 0 := by
    have h := b.orthonormal.1 ⟨v, hv⟩
    rw [hb] at h
    intro h0
    simp [h0] at h
  obtain ⟨r, hr⟩ := exists_real_of_hasEigenvalue (hT' i)
    (hasEigenvalue_of_hasEigenvector ⟨hmem, hv0⟩)
  exact ⟨r, by rw [← hr]; exact mem_eigenspace_iff.1 hmem⟩
end GroundTheory.Automorphic.CompactSelfAdjoint
