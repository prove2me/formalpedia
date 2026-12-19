-- Prove2me | solution 1 for ATG.no_saving
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:19:47.475999+00:00
-- url     : https://prove2.me/submissions/85187b3b-1673-4772-b9a9-a5c7b579a806

import Mathlib
import Definitions.hex_d3.hex_bc.Def_ATG_Core

set_option autoImplicit false
open ATG
open Filter Topology

-- In ℝ the supremum of an unbounded set of eventual lower bounds is zero.
private theorem unbounded_ratio :
    Filter.liminf (fun n : ℕ => ((n : ℝ) * (n + 1)) / n) atTop = 0 := by
  unfold Filter.liminf Filter.limsInf
  apply Real.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  have h : b + 1 ≤ b := by
    apply hb
    rw [Set.mem_ofPred_eq, Filter.eventually_map]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b),
      eventually_ge_atTop (1 : ℕ)] with n hn hp
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [mul_div_cancel_left₀ _ hpos.ne']
    linarith
  linarith

theorem solution : ¬ (∀ (w_Y diamS DeltaS : ℝ) (D_Y : ℕ) (P_Z : ℕ → ℝ) (b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (_hD : 0 < D_Y) (_hq : ∀ n, 1 ≤ q n) (_hε : ∀ n, 0 ≤ ε n)
    (_hbq : Tendsto (fun n => (b n : ℝ) / (q n : ℝ)) atTop (𝓝 0))
    (_hε0 : Tendsto ε atTop (𝓝 0))
    (_hbound : ∀ n, let α := log2 (1 + 3 * ε n); let β := (b n : ℝ) / ((b n : ℝ) + (q n : ℝ));
      α + β < 1 → (1 - α - β) * ((n : ℝ) * w_Y - P_Z n) ≤ (α + β) * diamS * log2 ((D_Y : ℝ) ^ n) + DeltaS * log2 3),
    Filter.liminf (fun n => P_Z n / (n : ℝ)) atTop ≥ w_Y) := by
  intro claim
  have h := claim 1 0 0 1 (fun n => (n : ℝ) * (n + 1)) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) Nat.zero_lt_one (fun _ => le_rfl) (fun _ => le_rfl)
    (by simp) tendsto_const_nhds (by
      intro n
      simp [log2]
      nlinarith [sq_nonneg (n : ℝ)])
  rw [unbounded_ratio] at h
  norm_num at h
