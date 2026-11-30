-- Prove2me | solution 1 for GroundTheory.LocalField.apply_mem_maximalUnramifiedExtension_of_vle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:55.010274+00:00
-- url     : https://prove2.me/submissions/e1cd1b0f-3e73-403d-b01d-462e1d4c462d

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Theorems.hex_9d.hex_68.Thm_GroundTheory_LocalField_natCast_residueField_ne_zero_iff
import Theorems.hex_f0.hex_7a.Thm_GroundTheory_LocalField_mem_unramifiedRoots_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
  (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
include he hε
namespace GroundTheory.LocalField
theorem _root_.solution {y : Ω}
    (hy : y ∈ maximalUnramifiedExtension K Ω) : ε y ∈ maximalUnramifiedExtension K' Ω' := by
  rw [maximalUnramifiedExtension_eq_adjoin] at hy ⊢
  have hS : unramifiedRoots K Ω ⊆ (transportField e.symm ε.symm (symm_algebraMap_transport e ε hε)
      (IntermediateField.adjoin K' (unramifiedRoots K' Ω')) : Set Ω) := by
    intro ξ hξ
    rw [SetLike.mem_coe, mem_transportField, RingEquiv.symm_symm]
    apply IntermediateField.subset_adjoin
    obtain ⟨m, hm, hξm⟩ := mem_unramifiedRoots_iff.1 hξ
    exact mem_unramifiedRoots_iff.2 ⟨m, (natCast_residueField_ne_zero_iff e he m).2 hm, by
      rw [← map_pow, hξm, map_one]⟩
  have := (IntermediateField.adjoin_le_iff.2 hS) hy
  rwa [mem_transportField, RingEquiv.symm_symm] at this
end GroundTheory.LocalField
