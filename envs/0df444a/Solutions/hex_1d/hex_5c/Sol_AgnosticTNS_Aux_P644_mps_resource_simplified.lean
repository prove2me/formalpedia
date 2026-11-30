-- Prove2me | solution 1 for AgnosticTNS.Aux.P644.mps_resource_simplified
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:35.153457+00:00
-- url     : https://prove2.me/submissions/d8ab8273-5c46-4154-a45a-9a21791811fd

import Mathlib
import Theorems.hex_df.hex_1b.Thm_AgnosticTNS_Aux_PTH_path_schedule_bounds

namespace AgnosticTNS.Aux.P644pf

lemma pow_clog_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ Nat.clog d r ≤ d * r := by
  rcases Nat.lt_or_ge 1 r with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) h
    have hpos : 0 < Nat.clog d r := Nat.clog_pos (by omega) h
    calc d ^ Nat.clog d r = d * d ^ (Nat.clog d r).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
      _ ≤ d * r := Nat.mul_le_mul_left _ h1.le
  · have : r = 1 := by omega
    subst this
    simp [Nat.clog_one_right]; omega

lemma pow_kappa_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ max 1 (Nat.clog d r) ≤ d * r := by
  rcases Nat.eq_zero_or_pos (Nat.clog d r) with h | h
  · rw [h]; simpa using Nat.le_mul_of_pos_right d hr
  · rw [max_eq_right h]; exact pow_clog_le d r hd hr

end AgnosticTNS.Aux.P644pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.P644pf in
theorem solution {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hn : 0 < n) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    χ ^ cwOrd G π * d ^ (max 1 (Nat.clog d (χ ^ cwOrd G π)) + 1) ≤ d ^ 2 * χ ^ (2 * cwOrd G π) ∧
    ∃ Ls : LearningSequence n, Ls.L = n ∧ ∀ i : Fin Ls.L,
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (2 * cwOrd G π) := by
  set c := cwOrd G π
  have hk : χ ^ c * d ^ (max 1 (Nat.clog d (χ ^ c)) + 1) ≤ d ^ 2 * χ ^ (2 * c) := by
    have := pow_kappa_le d (χ ^ c) hd (Nat.one_le_pow _ _ hχ)
    calc χ ^ c * d ^ (max 1 (Nat.clog d (χ ^ c)) + 1)
        = χ ^ c * (d ^ max 1 (Nat.clog d (χ ^ c)) * d) := by rw [pow_succ]
      _ ≤ χ ^ c * (d * χ ^ c * d) := by gcongr
      _ = d ^ 2 * χ ^ (2 * c) := by ring
  refine ⟨hk, ?_⟩
  obtain ⟨Ls, hL, -, -, hb⟩ := AgnosticTNS.Aux.PTH.path_schedule_bounds d χ hn hχ G π
  refine ⟨Ls, hL, fun i => ?_⟩
  obtain ⟨hr, -, ha⟩ := hb i
  change aR d Ls (rr G χ Ls) i ≤ 1 + max 1 (Nat.clog d (χ ^ c)) at ha
  change rr G χ Ls i ≤ χ ^ c at hr
  calc rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i
      ≤ χ ^ c * d ^ (max 1 (Nat.clog d (χ ^ c)) + 1) :=
        Nat.mul_le_mul hr (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ _ := hk
