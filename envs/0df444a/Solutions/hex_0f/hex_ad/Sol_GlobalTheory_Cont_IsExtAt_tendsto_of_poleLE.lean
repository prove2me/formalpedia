-- Prove2me | solution 1 for GlobalTheory.Cont.IsExtAt.tendsto_of_poleLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:14:11.306695+00:00
-- url     : https://prove2.me/submissions/ba536148-88c4-4b08-bb3f-e9eb064b1ada

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_Cont_laurentConst_unique
import Theorems.hex_29.hex_e2.Thm_GlobalTheory_Cont_IsExtAt_coeffAt_iff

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
namespace IsExtAt
theorem _root_.solution (a : IsExtAt h s₀ H) (b : PoleLE h s₀ k) (e : CoeffAt h s₀ (-k) c) :
    Tendsto (fun s => (s - s₀) ^ k * H s) (𝓝[≠] s₀) (𝓝 c) := by
  obtain ⟨c', hc'⟩ := a.poleLE_iff.mp b
  have h1 := a.coeffAt_iff.mp e
  have h2 := a.coeffAt_iff.mp (a.coeffAt_of_tendsto hc')
  rw [laurentConst_unique h1 h2]
  exact hc'
end IsExtAt
end GlobalTheory.Cont
