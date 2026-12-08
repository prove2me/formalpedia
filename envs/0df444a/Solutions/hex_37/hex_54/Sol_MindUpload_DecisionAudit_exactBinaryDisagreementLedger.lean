-- Prove2me | solution 1 for MindUpload.DecisionAudit.exactBinaryDisagreementLedger
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:45:49.075865+00:00
-- url     : https://prove2.me/submissions/e0df2bcf-b81f-4105-b8ea-c31d63922a76

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Count

abbrev Row := Bool × Bool × Bool

def dAB (xs : List Row) := xs.countP (fun x => x.1 != x.2.1)
def dAC (xs : List Row) := xs.countP (fun x => x.1 != x.2.2)
def dBC (xs : List Row) := xs.countP (fun x => x.2.1 != x.2.2)
def unanimous (xs : List Row) := xs.countP (fun x => (x.1 == x.2.1) && (x.1 == x.2.2))

theorem solution (n a b c w : ℕ) :
    (∃ xs : List Row, xs.length = n ∧
      dAB xs = a ∧ dAC xs = b ∧ dBC xs = c ∧ unanimous xs = w) ↔
    a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ 2 * w + a + b + c = 2 * n := by
  constructor
  · rintro ⟨xs, hlen, ha, hb, hc, hw⟩
    -- Key ledger identities for an arbitrary list, by induction on the list.
    have key : ∀ ys : List Row,
        dAB ys ≤ dAC ys + dBC ys ∧
        dAC ys ≤ dAB ys + dBC ys ∧
        dBC ys ≤ dAB ys + dAC ys ∧
        2 * unanimous ys + dAB ys + dAC ys + dBC ys = 2 * ys.length := by
      intro ys
      induction ys with
      | nil => simp [dAB, dAC, dBC, unanimous]
      | cons r ys ih =>
        obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
        obtain ⟨r1, r2, r3⟩ := r
        cases r1 <;> cases r2 <;> cases r3 <;>
          simp [dAB, dAC, dBC, unanimous] at ih1 ih2 ih3 ih4 ⊢ <;> omega
    obtain ⟨k1, k2, k3, k4⟩ := key xs
    rw [ha, hb, hc] at k1 k2 k3
    rw [ha, hb, hc, hw] at k4
    exact ⟨k1, k2, k3, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    -- Pattern counts: x rows of type (1,1,0), y of type (0,1,1), z of type (1,0,1).
    set x := (a + b - c) / 2 with hx
    set y := (b + c - a) / 2 with hy
    set z := (a + c - b) / 2 with hz
    refine ⟨List.replicate w (false, false, false) ++
        List.replicate x (false, true, true) ++
        List.replicate y (false, false, true) ++
        List.replicate z (true, false, true), ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [dAB, dAC, dBC, unanimous, List.countP_append, List.countP_replicate] <;> omega
