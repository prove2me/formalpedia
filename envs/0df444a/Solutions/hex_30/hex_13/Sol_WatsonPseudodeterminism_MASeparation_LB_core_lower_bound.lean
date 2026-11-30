-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.core_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:35:41.516737+00:00
-- url     : https://prove2.me/submissions/c93ca9c8-9ddf-46f6-b5ba-e1fbf2341088

import Theorems.hex_6a.hex_92.Thm_WatsonPseudodeterminism_MASeparation_LB_preprocess
import Theorems.hex_90.hex_8d.Thm_WatsonPseudodeterminism_MASeparation_LB_iter_step
import Theorems.hex_e7.hex_1b.Thm_WatsonPseudodeterminism_MASeparation_LB_iter_final

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace FINALCore

theorem width_le {h n : ℕ} (s : GadgetStructure h n) : s.width ≤ n := by
  classical
  unfold GadgetStructure.width
  exact (Finset.card_le_univ _).trans (by simp)

theorem t_le (r d : ℕ) (hr : 1 ≤ r) {F' : BlockInput (gadgetLength (r * r)) (r * r) →
    BlockInput (gadgetLength (r * r)) (r * r) → Bool} {t : ℕ} {z : Fin (r * r) → Bool}
    {s : GadgetStructure (gadgetLength (r * r)) (r * r)}
    {R : GadgetRectangle (gadgetLength (r * r)) (r * r)} {k : ℝ}
    (h : IterInv r d F' t z s R k) : t ≤ r := by
  have h2 := h.2.1
  have h3 : r * t ≤ r * r := by
    have := Nat.div_le_self (r * r) 2
    omega
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

end FINALCore

open FINALCore in
theorem solution (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hsound : ∀ x y, liftedFn (r * r) x y = some false → F' x y = false)
    (hdense : (2 : ℝ) ^ (-(d : ℝ)) *
        ((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).card : ℝ) ≤
      (((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).filter
        (fun p => F' p.1 p.2 = true)).card : ℝ))
    (hA : GoodApprox d F' (ValidSet (r * r)) 0.01)
    (hB : GoodApprox (2 * d ^ 2) F' (ValidSet (r * r)) (0.01 * (2 : ℝ) ^ (-(d : ℝ)))) :
    False := by
  obtain ⟨s0, R0, k0, h0⟩ := preprocess r d hr hreven hd1 hd2 F' hdense hB
  have hr1 : 1 ≤ r := by omega
  set M := (r + 1) * (r * r + 1) with hM
  have key : ∀ N : ℕ, ∀ (t : ℕ) (z : Fin (r * r) → Bool)
      (s : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ),
      IterInv r d F' t z s R k → M - (t * (r * r + 1) + s.width) ≤ N → False := by
    intro N
    induction N with
    | zero =>
      intro t z s R k h hN
      have ht := t_le r d hr1 h
      have hw := width_le s
      have : t * (r * r + 1) + s.width < M := by
        rw [hM]; nlinarith
      omega
    | succ N ih =>
      intro t z s R k h hN
      rcases le_or_gt (leftWeight z : ℝ) (((r * r : ℕ) : ℝ) / 6) with hl | hl
      · exact iter_final r d hr hreven hd1 hd2 F' hsound hA t z s R k h hl
      · obtain ⟨z', s', R', k', hc⟩ := iter_step r d hr hreven hd1 hd2 F' hA t z s R k h hl
        rcases hc with h' | ⟨h', hw'⟩
        · have ht := t_le r d hr1 h'
          have hw := width_le s
          have hw2 := width_le s'
          have : (t + 1) * (r * r + 1) + s'.width < M := by rw [hM]; nlinarith
          refine ih (t + 1) z' s' R' k' h' ?_
          have e : (t + 1) * (r * r + 1) = t * (r * r + 1) + (r * r + 1) := by ring
          omega
        · have ht := t_le r d hr1 h'
          have hw2 := width_le s'
          have : t * (r * r + 1) + s'.width < M := by rw [hM]; nlinarith
          refine ih t z' s' R' k' h' ?_
          omega
  exact key _ 0 (zeroOne (r * r)) s0 R0 k0 h0 le_rfl
