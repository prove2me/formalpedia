-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.strictGridHorizonLimitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:16:31.654432+00:00
-- url     : https://prove2.me/submissions/bfc10ada-c20f-4b8c-b698-55325b2ee034

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- The strict predecessor grid is exactly the set of grid indices before the
positive horizon, and its endpoint converges from below as the mesh shrinks. -/
theorem solution (d : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hdlim : Tendsto d atTop (𝓝 0)) (e : NNReal) (he : 0 < e) :
    let G := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
    (∀ n k : Nat, k ≤ G n ↔ (k : NNReal)*d n < e) ∧
      Tendsto (fun n => (G n : NNReal)*d n) atTop (𝓝[Iio e] e) := by
  dsimp only
  let G := fun n => Nat.ceil ((e : Real)/(d n : Real))-1
  have hdR (n : Nat) : 0 < (d n : Real) := by exact_mod_cast hd n
  have hceil (n : Nat) : 0 < Nat.ceil ((e : Real)/(d n : Real)) :=
    Nat.lt_ceil.mpr (by simpa using div_pos (show 0 < (e : Real) from by exact_mod_cast he) (hdR n))
  have hidx (n k : Nat) : k ≤ G n ↔ (k : NNReal)*d n < e := by
    have h : k ≤ G n ↔ k < Nat.ceil ((e : Real)/(d n : Real)) := by
      dsimp [G]
      have := hceil n
      omega
    rw [h,Nat.lt_ceil,lt_div_iff₀ (hdR n)]
    norm_cast
  have hlt (n : Nat) : (G n : NNReal)*d n < e := (hidx n _).mp le_rfl
  have hupper (n : Nat) : e ≤ (G n : NNReal)*d n+d n := by
    have h : G n+1 = Nat.ceil ((e : Real)/(d n : Real)) := by
      dsimp [G]
      have := hceil n
      omega
    have hh := (div_le_iff₀ (hdR n)).mp (Nat.le_ceil ((e : Real)/(d n : Real)))
    rw [← h] at hh
    push_cast at hh
    rw [add_mul,one_mul] at hh
    exact_mod_cast hh
  refine ⟨hidx,tendsto_nhdsWithin_iff.mpr ⟨?_,Filter.Eventually.of_forall hlt⟩⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.mp hdlim).2 (e-a) (tsub_pos_of_lt ha)] with n hn
    have hsum : a+d n < e := by
      have hh := add_lt_add_left hn a
      simpa [add_comm a,tsub_add_cancel_of_le ha.le] using hh
    exact lt_of_add_lt_add_right (hsum.trans_le (hupper n))
  · intro a ha
    exact Filter.Eventually.of_forall fun n => (hlt n).trans ha
