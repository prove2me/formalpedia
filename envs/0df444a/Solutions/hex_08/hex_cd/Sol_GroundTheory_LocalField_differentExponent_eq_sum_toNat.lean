-- Prove2me | solution 1 for GroundTheory.LocalField.differentExponent_eq_sum_toNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:00.647409+00:00
-- url     : https://prove2.me/submissions/b959dac1-63ab-4478-8a67-4b4ff78ee28a

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_cf.hex_04.Thm_GroundTheory_LocalField_differentExponent_eq_sum_lowerIndex
import Theorems.hex_0f.hex_e4.Thm_GroundTheory_LocalField_lowerIndex_ne_top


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
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution [DecidableEq (L ≃ₐ[K] L)] :
    differentExponent K L =
      ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (lowerIndex K L σ).toNat := by
  have h := differentExponent_eq_sum_lowerIndex K L
  rw [Finset.sum_congr rfl fun σ hσ ↦
    (ENat.natCast_toNat (lowerIndex_ne_top (Finset.ne_of_mem_erase hσ))).symm, ← Nat.cast_sum] at h
  exact_mod_cast h
end GroundTheory.LocalField
