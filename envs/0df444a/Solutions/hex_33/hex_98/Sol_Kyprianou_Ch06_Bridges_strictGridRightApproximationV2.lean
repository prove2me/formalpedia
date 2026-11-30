-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.strictGridRightApproximationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:59:11.689174+00:00
-- url     : https://prove2.me/submissions/5deeac5c-fba1-45c1-8dd1-5763b0d52772

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A shrinking positive mesh contains right approximants of every time
strictly preceding the horizon; the approximants themselves are strictly prior. -/
theorem solution (d : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hdlim : Tendsto d atTop (𝓝 0)) (t e : NNReal) (hte : t < e) :
    ∃ k : Nat → Nat,
      (∀ᶠ n in atTop, t ≤ (k n : NNReal)*d n ∧ (k n : NNReal)*d n < e) ∧
      Tendsto (fun n => (k n : NNReal)*d n) atTop (𝓝 t) := by
  let k (n : Nat) := Nat.ceil ((t : Real)/(d n : Real))
  let v (n : Nat) := (k n : NNReal)*d n
  have hlow (n : Nat) : t ≤ v n := by
    apply NNReal.coe_le_coe.mp
    have hc := Nat.le_ceil ((t : Real)/(d n : Real))
    exact (div_le_iff₀ (by exact_mod_cast hd n)).mp hc
  have hup (n : Nat) : v n < t+d n := by
    apply NNReal.coe_lt_coe.mp
    have hdiv : 0 ≤ (t : Real)/(d n : Real) := div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have hc := Nat.ceil_lt_add_one hdiv
    have h := mul_lt_mul_of_pos_right hc (show 0 < (d n : Real) from by exact_mod_cast hd n)
    rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast (hd n).ne'),one_mul] at h
    exact h
  have htlim : Tendsto (fun n => t+d n) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add hdlim
  refine ⟨k,?_,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htlim hlow
    (fun n => (hup n).le)⟩
  filter_upwards [(tendsto_order.mp htlim).2 e hte] with n hn
  exact ⟨hlow n,(hup n).trans hn⟩
