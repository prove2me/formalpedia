-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.pair_sub_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:43.027221+00:00
-- url     : https://prove2.me/submissions/352c5aee-21c8-4c44-b170-bed66a4b1873

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_f6.hex_6c.Thm_GroundTheory_Automorphic_Reduction_chain_sub_ge
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable {m : ℕ} {x : Fin (m + 1) → ℝ} {L : ℝ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (hx : ∀ l : Fin m, L ≤ x l.castSucc - x l.succ) {i j : Fin (m + 1)}
    (hij : i < j) : ((m : ℝ) + 1) * min L 0 ≤ x i - x j := by
  have hk : (i : ℕ) + ((j : ℕ) - i) < m + 1 := by have := j.isLt; omega
  have h := chain_sub_ge hx ((j : ℕ) - i) i hk
  have hj : (⟨i + ((j : ℕ) - i), hk⟩ : Fin (m + 1)) = j := by ext; simp; omega
  rw [hj] at h
  refine le_trans ?_ h
  have hle : (((j : ℕ) - i : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    have := j.isLt
    have : (j : ℕ) - i ≤ m + 1 := by omega
    exact_mod_cast this
  nlinarith [min_le_right L 0]
end GroundTheory.Automorphic.Reduction
