-- Prove2me | Definitions.hex_ae.hex_a3.Def_HotellingEq_approxSec4Multi
-- name    : HotellingEq_approxSec4Multi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:18.350986+00:00
-- url     : https://prove2.me/theorems/aea3b003-dddc-5cef-95db-8902e897d90f
-- title:
--   The algorithm of Theorem 9 (App. D.5)
-- statement:
--   The algorithm of Theorem 9: the quantile profile if ϵ ≥ 1/(4m); otherwise the α-grid, the D.2.1 table with the D.5 conditions (slack 2ϵ) on the grid with the cumulative oracle, and the profile Ψ = (S, λ) read off the table from a start cell with value 1. arXiv:2412.12523v2, PDF pp. 37-38.
-- source:
--   arXiv:2412.12523v2, Appendix D.5

import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4
import Definitions.hex_b7.hex_e6.Def_HotellingEq_multiTable

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open Counted

/-!
# Appendix D.5: the algorithm of Theorem 9 (PDF pp. 37-38)
-/

/-- **The algorithm of Theorem 9**: if `ϵ ≥ 1/(4m)` output the quantile profile (one candidate per
quantile); otherwise build the `α`-grid (`α ≤ ϵ/(4M)`), fill the D.2.1 table with the D.5
conditions (slack `2ϵ`) on candidate set `P_α` with the cumulative oracle, and output the profile
`Ψ = (S, λ)` found from a start cell with `T(η′) = 1` (the quantile profile if there is none). -/
def approxSec4Multi (R M ε : ℝ) (m : ℕ) (cdf : ℝ → ℝ) (Cut : ℝ → ℝ → ℝ) :
    Counted (ℝ →₀ ℕ) := do
  let a ← mul 4 (m : ℝ)
  let b ← div 1 a
  let big ← le b ε
  if big then do
    let L ← quantilesC m Cut
    pure (listToProfile (L.map fun x => (x, 1)))
  else do
    let P ← gridC R M ε
    let e2 ← mul 2 ε
    let Fq := queryCdf cdf
    let V ← mValsC P Fq R m
    let tb ← mtables P V Fq R e2 m m
    let o ← findL (startDomM P V m) (fun c => lookup (tb c.1) c.2)
    match o with
    | none => do
        let L ← quantilesC m Cut
        pure (listToProfile (L.map fun x => (x, 1)))
    | some c => do
        let L ← mTrace P V e2 tb (m + 1) c.1 c.2
        pure (listToProfile L)

end HotellingEq


