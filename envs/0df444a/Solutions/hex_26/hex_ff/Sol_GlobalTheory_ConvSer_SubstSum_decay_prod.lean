-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.decay_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:13.690799+00:00
-- url     : https://prove2.me/submissions/e513a9c1-9412-424f-a108-18113c4efd08

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
import Theorems.hex_43.hex_ff.Thm_GlobalTheory_ConvSer_SubstSum_decay_one
import Theorems.hex_27.hex_6e.Thm_GlobalTheory_ConvSer_SubstSum_Decay_mul
import Theorems.hex_a3.hex_97.Thm_GlobalTheory_ConvSer_SubstSum_Decay_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
namespace GlobalTheory.ConvSer.SubstSum
theorem _root_.solution {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {σ : Type} (t : Finset σ)
    (s : σ → MvPowerSeries τ K) (hs : ∀ i, Decay θ 1 (s i)) (ν : σ → ℕ) :
    Decay θ (∑ i ∈ t, ν i) (∏ i ∈ t, s i ^ ν i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · rw [Finset.prod_empty, Finset.sum_empty]
    exact decay_one θ
  · intro a t ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Decay.pow h0 h1 (hs a) (ν a)).mul h0 h1 ih
end GlobalTheory.ConvSer.SubstSum
