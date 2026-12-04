-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_hilbFn_radical_eq_offBlocks_d1ba1c1c903a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:47:43.02808+00:00
-- url     : https://prove2.me/submissions/3b1b8f61-871b-44b5-bbf9-4cc4e8791ec0

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
import Theorems.hex_82.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_radical_iff_offBlocks_db71da8cc6f6
import Theorems.hex_3d.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_gradedPiece_eq_674d01b78306

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {m : K → ℤ} (hm : ∀ k, 1 ≤ m k) :
    hilbFn I.radical m = hilbFn (vanishingIdeal ℂ (zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})) m := by
  unfold hilbFn
  have h0 : ∀ k, 0 ≤ m k := fun k => le_trans zero_le_one (hm k)
  rw [if_pos h0, if_pos h0]
  congr 1
  refine finrank_gradedPiece_eq _ fun f hf => mem_radical_iff_offBlocks I (m := fun k => (m k).toNat) (fun k => ?_) ?_
  · have := hm k
    omega
  · rwa [mem_weightedHomogeneousSubmodule] at hf
end GroundTheory.Heights₂.Heights.HilbertSamuel
