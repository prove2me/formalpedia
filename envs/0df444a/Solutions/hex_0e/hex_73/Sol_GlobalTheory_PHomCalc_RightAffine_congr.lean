-- Prove2me | solution 1 for GlobalTheory.PHomCalc.RightAffine.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:26:30.903353+00:00
-- url     : https://prove2.me/submissions/c97f1e3a-32b0-4f79-be03-9cc8e62948dd

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc
namespace GlobalTheory.PHomCalc
namespace RightAffine
theorem _root_.solution {f g : ℝ → ℝ} {r k ε : ℝ} (hε : 0 < ε)
    (hfg : ∀ t ∈ Set.Icc r (r + ε), f t = g t) (hf : RightAffine f r k) : RightAffine g r k := by
  obtain ⟨δ, hδ, hf⟩ := hf
  refine ⟨min δ ε, lt_min hδ hε, fun t ht => ?_⟩
  have ht1 : t ∈ Set.Icc r (r + δ) := ⟨ht.1, ht.2.trans (by linarith [min_le_left δ ε])⟩
  have ht2 : t ∈ Set.Icc r (r + ε) := ⟨ht.1, ht.2.trans (by linarith [min_le_right δ ε])⟩
  have hr : r ∈ Set.Icc r (r + ε) := ⟨le_rfl, by linarith⟩
  rw [← hfg t ht2, ← hfg r hr, hf t ht1]
end RightAffine
end GlobalTheory.PHomCalc
