-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.no_success_before_of_allHorizonBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:28.060079+00:00
-- url     : https://prove2.me/submissions/baf8c6c6-e725-4646-a58d-f0b775a6f314

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_a2.hex_68.Thm_V7_Stage7StrictRandomizedExpected_causalTrace_take
import Theorems.hex_8d.hex_4a.Thm_V7_Stage7StrictRandomizedExpected_success_impossible_on_bounded_affine_event


set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps0 : 0 < eps)
    (heps : ∀ ω, (method ω).eps = eps)
    (hx0 : ∀ ω, (method ω).x0 = x0) (N : ℕ) (ω : Ω)
    (hgood :
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      ∀ m ≤ N,
        (method ω).output m
          (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H) :
    ∀ m ≤ N, ¬ StrictSuccessThrough (method ω) (hardOracle eps x0 H)
      (causalTrace method x0 (hardOracle eps x0 H) m ω) m := by
  intro m hm
  apply success_impossible_on_bounded_affine_event method x0 eps H heps0 heps hx0 m ω
  constructor
  · intro obs hobs
    apply hgood.1 obs
    have ht := causalTrace_take method x0 (strictAffineOracle eps x0) hm ω
    apply List.mem_of_mem_take
    rw [ht]
    exact hobs
  · exact hgood.2 m hm
end V7.Stage7StrictRandomizedExpected
