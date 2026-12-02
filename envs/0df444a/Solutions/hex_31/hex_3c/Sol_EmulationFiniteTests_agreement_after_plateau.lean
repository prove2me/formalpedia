-- Prove2me | solution 1 for EmulationFiniteTests.agreement_after_plateau
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:41:59.697951+00:00
-- url     : https://prove2.me/submissions/c58e7cab-1636-4b84-86b2-df26d97c9531

import Mathlib.Data.Fin.Basic

theorem solution {S I O : Type*}
    (step : S → I → S) (out : S → O) (k : Nat)
    (h : ∀ p q : S,
      (∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)) →
      ∀ w : List I, w.length ≤ k + 1 → out (w.foldl step p) = out (w.foldl step q)) :
    ∀ p q : S,
      (∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)) →
      ∀ w : List I, out (w.foldl step p) = out (w.foldl step q) := by
  intro p q hpq w
  induction w generalizing p q with
  | nil => exact hpq [] (Nat.zero_le k)
  | cons i w ih =>
    -- The successors under `i` again agree on all words of length at most `k`.
    have hsucc : ∀ u : List I, u.length ≤ k →
        out (u.foldl step (step p i)) = out (u.foldl step (step q i)) := by
      intro u hu
      have hlen : (i :: u).length ≤ k + 1 := by
        simp only [List.length_cons]
        omega
      simpa only [List.foldl_cons] using h p q hpq (i :: u) hlen
    simpa only [List.foldl_cons] using ih (step p i) (step q i) hsucc
