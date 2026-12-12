-- Prove2me | solution 2 for Helfgott.typeI1_first_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T02:05:11.665949+00:00
-- url     : https://prove2.me/submissions/c84c336f-4b78-4294-b6b4-19cb77ccf2a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Definitions.hex_35.hex_b9.Def_V2Xj_FirstChoiceTypeI
import Definitions.hex_f6.hex_66.Def_V2T29_EtaTwoBridge
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

set_option maxRecDepth 4000000
set_option maxHeartbeats 1600000

open Real Finset

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖Helfgott.typeILog α (T ^ 3) (Helfgott.U1book T (Helfgott.delta0book δ * q))‖ ≤
      3.8 * (2 * T ^ 3 / (Helfgott.delta0book δ * Nat.totient q)) +
        (Real.log (Helfgott.delta0book δ * q) + 2.96) * (2 * T ^ 3 / (Helfgott.delta0book δ * q)) +
        0.014 * (T ^ 2 * √T) := by
  haveI hR : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  have hA : TernaryGoldbach.MinorArcs.Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2) :=
    ⟨hq1, hcop, hα, hδQ, hqQ⟩
  have h := TernaryGoldbach.MinorArcs.typeI1_first (α := α) (δ := δ) (T := T) (a := a) (q := q)
    hT hA hqT
  have hebook : ∀ x : ℝ, Helfgott.ebook x = TernaryGoldbach.e x := fun x => rfl
  simpa only [Helfgott.etaTwo_eq_eta2, hebook, Helfgott.typeILog,
    TernaryGoldbach.MinorArcs.typeILog, Helfgott.U1book, Helfgott.delta0book,
    TernaryGoldbach.MinorArcs.U1, TernaryGoldbach.MinorArcs.delta0] using h
