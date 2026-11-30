-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.allHorizonBoundedEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:12.805695+00:00
-- url     : https://prove2.me/submissions/7eed5a88-b3f7-4661-990d-dd5d11b4af2b

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_81.hex_3e.Thm_V7_Stage7StrictRandomizedExpected_allHorizonDisplacementBound_measurable
import Theorems.hex_c2.hex_2a.Thm_V7_Stage7StrictRandomizedExpected_allHorizonDisplacementBound_lt_iff

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ)
    (N : ℕ) {H : ℝ} (hH : 0 < H) :
    MeasurableSet {ω |
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      ∀ m ≤ N,
        (method ω).output m
          (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H} := by
  have hm := allHorizonDisplacementBound_measurable method x0 eps N
  have hs : MeasurableSet {ω | allHorizonDisplacementBound method x0 eps N ω < H} :=
    hm measurableSet_Iio
  convert hs using 1
  ext ω
  exact (allHorizonDisplacementBound_lt_iff method x0 eps N ω hH).symm
end V7.Stage7StrictRandomizedExpected
