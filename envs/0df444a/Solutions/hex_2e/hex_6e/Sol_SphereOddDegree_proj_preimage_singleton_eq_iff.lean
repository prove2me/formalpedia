-- Prove2me | solution 1 for SphereOddDegree.proj_preimage_singleton_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:46.527134+00:00
-- url     : https://prove2.me/submissions/bdcab6e9-eaf7-4ee8-bca0-af2e43bc2c5d

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} {q₁ q₂ : RP n} :
    proj n ⁻¹' {q₁} = proj n ⁻¹' {q₂} ↔ q₁ = q₂ := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨x, rfl⟩ := RP.exists_rep q₁
  have hmem : x ∈ proj n ⁻¹' {q₂} := h ▸ Set.mem_preimage.mpr rfl
  exact (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem))
end SphereOddDegree
