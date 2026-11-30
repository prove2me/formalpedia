-- Prove2me | solution 1 for GlobalTheory.HermOpBound.entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:27:49.780394+00:00
-- url     : https://prove2.me/submissions/351e685f-d759-4f22-9297-d661b093845b

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
import Theorems.hex_b1.hex_9a.Thm_GlobalTheory_HermOpBound_entry
import Theorems.hex_fb.hex_07.Thm_GlobalTheory_HermOpBound_expand
import Theorems.hex_43.hex_28.Thm_GlobalTheory_HermOpBound_norm_comb_sq_le
import Theorems.hex_94.hex_b2.Thm_GlobalTheory_HermOpBound_c_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound
namespace GlobalTheory.HermOpBound
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hM : M.IsHermitian)
    (hQ : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ c * ‖v‖ ^ 2)
    (a b : Fin n) : ‖M a b‖ ≤ 2 * c := by
  have hc := c_nonneg M c hQ a
  have key : ∀ s : ℂ, ‖s‖ = 1 →
      0 ≤ (M a a + s * M a b + star s * star (M a b) + star s * s * M b b).re ∧
      (M a a + s * M a b + star s * star (M a b) + star s * s * M b b).re ≤ 4 * c := by
    intro s hs
    obtain ⟨h0, h1⟩ := hQ (Pi.single a 1 + s • Pi.single b 1)
    rw [expand, entry, entry, entry, entry, ← hM.apply b a] at h0 h1
    have hn := norm_comb_sq_le a b s hs
    exact ⟨h0, h1.trans ((mul_le_mul_of_nonneg_left hn hc).trans_eq (by ring))⟩
  obtain ⟨p1, p1'⟩ := key 1 (by simp)
  obtain ⟨p2, p2'⟩ := key (-1) (by simp)
  obtain ⟨p3, p3'⟩ := key Complex.I (by simp)
  obtain ⟨p4, p4'⟩ := key (-Complex.I) (by simp)
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im] at p1 p1' p2 p2' p3 p3' p4 p4'
  have hre : |(M a b).re| ≤ c := abs_le.2 ⟨by linarith, by linarith⟩
  have him : |(M a b).im| ≤ c := abs_le.2 ⟨by linarith, by linarith⟩
  calc ‖M a b‖ ≤ |(M a b).re| + |(M a b).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * c := by linarith
end GlobalTheory.HermOpBound
