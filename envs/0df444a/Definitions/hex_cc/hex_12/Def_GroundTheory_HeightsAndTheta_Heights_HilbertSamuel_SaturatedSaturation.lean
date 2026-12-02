-- Prove2me | Definitions.hex_cc.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SaturatedSaturation
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SaturatedSaturation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:21.565981+00:00
-- url     : https://prove2.me/theorems/cc1250c4-8dc1-5417-96a5-ee48d96f0e9f
-- title:
--   Saturated Saturation
-- statement:
--   Definitions and structural lemmas for Saturated Saturation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SaturatedSaturation.lean

import Mathlib
import Definitions.hex_fe.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLattice
import Definitions.hex_9f.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Assembly
import Definitions.hex_77.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PRelSlopeQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open NumberField TensorProduct ComplexAt
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
noncomputable section
section Had
variable {K : Type} [Field K] [NumberField K]
def saturation {M : Type*} [AddCommGroup M] [Module (𝓞 K) M] (F : Submodule (𝓞 K) M) :
    Submodule (𝓞 K) M where
  carrier := {x | ∃ a : 𝓞 K, a ≠ 0 ∧ a • x ∈ F}
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨b * a, mul_ne_zero hb ha, ?_⟩
    have : (b * a) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, mul_smul, mul_comm, mul_smul]
    rw [this]
    exact F.add_mem (F.smul_mem b hx) (F.smul_mem a hy)
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact F.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    refine ⟨a, ha, ?_⟩
    rw [smul_comm]
    exact F.smul_mem c hx
end Had
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


