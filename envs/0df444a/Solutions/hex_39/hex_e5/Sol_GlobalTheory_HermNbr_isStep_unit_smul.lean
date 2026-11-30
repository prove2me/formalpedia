-- Prove2me | solution 1 for GlobalTheory.HermNbr.isStep_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:41.429031+00:00
-- url     : https://prove2.me/submissions/11ab3214-8681-4c30-b00f-3f6a099fbdee

import Mathlib
import Definitions.hex_72.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PerpEqPerpNb
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Theorems.hex_81.hex_ec.Thm_GlobalTheory_HermNbr_hf_algSmul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution (c : O ≃+* O) (cK : K ≃+* K)
    (hcK : ∀ x, cK (algebraMap O K x) = algebraMap O K (c x))
    {J : Matrix (Fin r) (Fin r) K} {ϖ : O} {L : Submodule O (Fin r → K)} {v : Fin r → K}
    (hs : IsStep cK J ϖ L v) {b : O} (hb : IsUnit b) : IsStep cK J ϖ L (b • v) := by
  obtain ⟨hv, hw, hvv⟩ := hs
  refine ⟨fun h => hv ?_, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hb
    have := L.smul_mem ((u⁻¹ : Oˣ) : O) h
    rwa [smul_smul, Units.inv_mul, one_smul] at this
  · rw [smul_comm]; exact L.smul_mem b hw
  · rw [hf_algSmul_left, hf_algSmul_right, hcK]
    exact mul_mem ⟨_, rfl⟩ (mul_mem ⟨_, rfl⟩ hvv)
end GlobalTheory.HermNbr
