-- Prove2me | solution 1 for Kyprianou.Ch05.strictPositivePathZeroClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:13:02.26082+00:00
-- url     : https://prove2.me/submissions/1b9d9999-7ad5-4296-aeed-7f7aa7a2b0bb

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- A strictly increasing path starting at zero is positive at every positive time. Its strict upward clock at zero is bounded by every positive time and hence is zero. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0) :
    sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ 0 < f t}) = 0 := by
  let T : ENNReal := sInf ((fun t : NNReal => (t : ENNReal)) ''
    {t : NNReal | 0 < t ∧ 0 < f t})
  have hle (t : NNReal) (ht : 0 < t) : T ≤ (t : ENNReal) := by
    apply sInf_le
    refine ⟨t,⟨ht,?_⟩,rfl⟩
    rw [← hz]
    exact hf ht
  have hfin : T ≠ ⊤ := ne_of_lt ((hle 1 zero_lt_one).trans_lt ENNReal.coe_lt_top)
  change T = 0
  by_contra hne
  have hpos : 0 < T.toNNReal := ENNReal.toNNReal_pos hne hfin
  have ht : 0 < T.toNNReal / 2 := div_pos hpos (by norm_num)
  have hc := hle (T.toNNReal / 2) ht
  rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe] at hc
  have hlt : T.toNNReal / 2 < T.toNNReal := div_lt_self hpos (by norm_num)
  exact (not_lt_of_ge hc) hlt

