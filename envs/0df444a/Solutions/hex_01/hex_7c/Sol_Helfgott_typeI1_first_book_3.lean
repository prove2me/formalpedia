-- Prove2me | solution 3 for Helfgott.typeI1_first_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T10:03:23.982652+00:00
-- url     : https://prove2.me/submissions/044b0f3b-5eed-4e42-bd1e-efea7879e481
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_21.hex_39.Def_TGRZ_TG19_TypeI1First
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Theorems.hex_68.hex_2a.Thm_Helfgott_ramareMoebius_of_plattGRH_book5

open MeasureTheory Real Finset

set_option maxHeartbeats 1600000

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖Helfgott.typeILog α (T ^ 3) (Helfgott.U1book T (Helfgott.delta0book δ * q))‖ ≤
      3.8 * (2 * T ^ 3 / (Helfgott.delta0book δ * Nat.totient q)) +
        (Real.log (Helfgott.delta0book δ * q) + 2.96) *
          (2 * T ^ 3 / (Helfgott.delta0book δ * q)) + 0.014 * (T ^ 2 * √T) := by
  haveI : Fact TernaryGoldbach.RamareMoebius :=
    ⟨Helfgott.ramareMoebius_of_plattGRH_book5 WeakGoldbach.platt_grh_verification⟩
  have hApp : TernaryGoldbach.MinorArcs.Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2) :=
    ⟨hq1, hcop, hα, hδQ, hqQ⟩
  have key := TernaryGoldbach.MinorArcs.typeI1_first (α := α) (δ := δ) (T := T) (a := a) (q := q)
    hT hApp hqT
  simpa only [Helfgott.U1book, Helfgott.delta0book, TernaryGoldbach.MinorArcs.U1,
    TernaryGoldbach.MinorArcs.delta0, Helfgott.typeILog, TernaryGoldbach.MinorArcs.typeILog,
    TernaryGoldbach.e, Helfgott.ebook, Helfgott.etaTwo, TernaryGoldbach.Helfgott.eta2] using key
