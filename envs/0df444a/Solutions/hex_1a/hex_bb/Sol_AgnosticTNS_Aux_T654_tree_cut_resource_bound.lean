-- Prove2me | solution 1 for AgnosticTNS.Aux.T654.tree_cut_resource_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:28:16.548131+00:00
-- url     : https://prove2.me/submissions/6460010e-5d04-44a0-9a17-a06dd608d315

import Mathlib
import Theorems.hex_eb.hex_96.Thm_AgnosticTNS_Aux_TCS_tree_cut_schedule_bounds

namespace AgnosticTNS.Aux.T654pf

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

end AgnosticTNS.Aux.T654pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.T654pf in
theorem solution (n d χ k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hχ : 1 ≤ χ) (hw : tcWidth G D ≤ k) :
    ∃ Ls : LearningSequence n, Ls.L ≤ n ∧ ∀ i,
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        χ ^ k * d ^ (k * (1 + (Finset.univ.sup fun j => (Ls.I j).card) * max 1 (Nat.clog d χ))) ∧
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        (d * χ) ^ (k * ((Finset.univ.sup fun j => (Ls.I j).card) + 1)) := by
  obtain ⟨m, That, Xhat, ρ, Ls, σ, hE, -, hL, -, hstr, hb⟩ :=
    AgnosticTNS.Aux.TCS.tree_cut_schedule_bounds n d χ k G D hn hd hχ hw
  have hLn : Ls.L ≤ n := by
    have hne : ∀ i, (Ls.F i).Nonempty := fun i => by rw [(hstr i).1]; exact hE.2.1 _
    calc Ls.L = (Finset.univ : Finset (Fin Ls.L)).card := by simp
      _ ≤ ∑ i, (Ls.F i).card := by
          rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun i _ => (hne i).card_pos
      _ = (Finset.univ.biUnion Ls.F).card :=
          (Finset.card_biUnion (fun i _ j _ hij => Ls.F_disjoint i j hij)).symm
      _ ≤ n := (Finset.card_le_univ _).trans (by simp)
  refine ⟨Ls, hLn, fun i => ?_⟩
  set b := Finset.univ.sup fun j => (Ls.I j).card
  set κ := max 1 (Nat.clog d χ)
  obtain ⟨hr, -, ha⟩ := hb i
  have h1 : rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤ χ ^ k * d ^ (k * (1 + b * κ)) :=
    Nat.mul_le_mul hr (Nat.pow_le_pow_right (by omega) ha)
  refine ⟨h1, h1.trans ?_⟩
  have hκ := pow_kappa_le d χ hd hχ
  calc χ ^ k * d ^ (k * (1 + b * κ)) = χ ^ k * d ^ k * ((d ^ κ) ^ b) ^ k := by
        rw [mul_add, mul_one, pow_add, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ χ ^ k * d ^ k * ((d * χ) ^ b) ^ k := by gcongr
    _ = (d * χ) ^ (k * (b + 1)) := by ring
