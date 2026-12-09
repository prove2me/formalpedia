-- Prove2me | solution 1 for DownwardClosedDelegationCore.bernstein_positive_cone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:00:31.075403+00:00
-- url     : https://prove2.me/submissions/5bfa79c2-9eb8-4a94-83be-ac99b385b880

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q
import Theorems.hex_40.hex_ef.Thm_DownwardClosedDelegationCore_ipow_nonneg
import Theorems.hex_36.hex_51.Thm_DownwardClosedDelegationCore_sumTo_nonneg

open DownwardClosedDelegationCore

theorem solution (d : Nat) (c : Nat → Int) (x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : ∀ k, k ≤ d → 0 ≤ c k) :
    0 ≤ sumTo d (fun k => c k * bernsteinTerm d k x y) := by
  apply sumTo_nonneg
  intro k hk
  have hb : 0 ≤ bernsteinTerm d k x y := by
    unfold bernsteinTerm
    apply Int.mul_nonneg
    · omega
    · exact Int.mul_nonneg (ipow_nonneg x hx k) (ipow_nonneg y hy (d - k))
  exact Int.mul_nonneg (hc k hk) hb
