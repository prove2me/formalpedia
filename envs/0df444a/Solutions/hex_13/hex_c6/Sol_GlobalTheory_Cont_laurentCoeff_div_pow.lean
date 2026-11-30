-- Prove2me | solution 1 for GlobalTheory.Cont.laurentCoeff_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:56:03.82044+00:00
-- url     : https://prove2.me/submissions/abc7f239-10db-45ca-9691-fa1016657d9a

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_Cont_laurentConst_div_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
theorem _root_.solution {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (hg : HasFPowerSeriesAt g p s₀) (i k : ℕ) :
    LaurentCoeff (fun s => g s / (s - s₀) ^ k) s₀ (i - k) (p.coeff i) := by
  unfold LaurentCoeff
  refine laurentConst_congr (laurentConst_div_pow i hg) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  rw [neg_sub, zpow_sub₀ hd, zpow_natCast, zpow_natCast]
  field_simp
end GlobalTheory.Cont
