-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:17.21027+00:00
-- url     : https://prove2.me/submissions/eb48626e-31e4-4060-aa0c-4da09d12962d

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_bd.hex_71.Thm_GlobalTheory_PhiGam_Model_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution (x : k) (m : ℕ) : ∀ (c : k) (b : k⟦X⟧), ∃ b' : k⟦X⟧,
    ((nab (lin (gA k)) - algebraMap k (Module.End k k⸨X⸩) x) ^ m) (c • (vv k)⁻¹ + b)
      = ((1 - x) ^ m * c) • (vv k)⁻¹ + b' := by
  induction m with
  | zero => intro c b; exact ⟨b, by simp⟩
  | succ m ih =>
    intro c b
    obtain ⟨b₁, hb₁⟩ := step x c b
    obtain ⟨b₂, hb₂⟩ := ih ((1 - x) * c) b₁
    refine ⟨b₂, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hb₁, hb₂, pow_succ, mul_assoc]
end GlobalTheory.PhiGam.Model
