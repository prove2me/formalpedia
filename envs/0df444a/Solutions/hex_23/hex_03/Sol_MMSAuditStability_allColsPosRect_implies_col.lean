-- Prove2me | solution 1 for MMSAuditStability.allColsPosRect_implies_col
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:34:57.942343+00:00
-- url     : https://prove2.me/submissions/41952895-6d67-4d53-982b-9fbf36d4c968

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (U1 U2 U3 U4 W1 W2 W3 W4 : Int) (du dw : Nat) (P : BPoly)
    (h : allColsPosRect U1 U2 U3 U4 W1 W2 W3 W4 du dw P = true) :
    ∀ k, k ≤ du → allPos (toHomSubst W1 W2 W3 W4 dw (getCol k (P.map (toHomSubst U1 U2 U3 U4 du)))) = true := by
  unfold allColsPosRect at h
  suffices ∀ n, allColsPosRect.go W1 W2 W3 W4 dw (P.map (toHomSubst U1 U2 U3 U4 du)) n = true →
      ∀ k, k < n → allPos (toHomSubst W1 W2 W3 W4 dw (getCol k (P.map (toHomSubst U1 U2 U3 U4 du)))) = true by
    intro k hk
    exact this (du + 1) h k (Nat.lt_succ_of_le hk)
  intro n hn
  induction n with
  | zero => intro k hk; cases hk
  | succ m ih =>
    unfold allColsPosRect.go at hn
    have hcur : allPos (toHomSubst W1 W2 W3 W4 dw (getCol m (P.map (toHomSubst U1 U2 U3 U4 du)))) = true := by
      cases h1 : allPos (toHomSubst W1 W2 W3 W4 dw (getCol m (P.map (toHomSubst U1 U2 U3 U4 du))))
      · rw [h1] at hn; cases hn
      · rfl
    have hrest : allColsPosRect.go W1 W2 W3 W4 dw (P.map (toHomSubst U1 U2 U3 U4 du)) m = true := by
      rw [hcur] at hn; exact hn
    intro k hk
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq => rw [heq]; exact hcur
    | inr hlt => exact ih hrest k hlt
