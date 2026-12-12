-- Prove2me | solution 1 for Helfgott.typeII_first_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T01:51:43.744862+00:00
-- url     : https://prove2.me/submissions/954da508-800a-418b-b323-8193d0e14729
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_39.hex_a4.Def_TGRZ_TypeIDefs2
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
import Definitions.hex_df.hex_d0.Def_V2T31_TIIFirst
import Theorems.hex_a1.hex_1f.Thm_Helfgott_typeII_637_book
import Theorems.hex_e4.hex_59.Thm_Helfgott_typeII_640_book
import Theorems.hex_8a.hex_b9.Thm_Helfgott_typeII_rest_le_book

set_option maxRecDepth 4000000
set_option maxHeartbeats 1600000

open Real

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖Helfgott.typeIIbook α (T ^ 3) (Helfgott.U1book T (Helfgott.delta0book δ * q)) (Helfgott.V1book T)‖ ≤
      T ^ 3 / √(Helfgott.delta0book δ * Nat.totient q) *
          (√(Helfgott.Cxtbook T (Helfgott.delta0book δ * q) * (Real.log (Helfgott.delta0book δ * q) + 0.002) +
              Real.log (4 * (Helfgott.delta0book δ * q)) / 2) *
            √(0.30214 * Real.log (Helfgott.delta0book δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by
  haveI : TernaryGoldbach.MinorArcs.TIIInputs :=
    { h637 := Helfgott.typeII_637_book
      h640 := Helfgott.typeII_640_book
      hrest := Helfgott.typeII_rest_le_book }
  have hA : TernaryGoldbach.MinorArcs.Approx2 α (T ^ 3) δ a q (3 / 4 * T ^ 2) :=
    ⟨hq1, hcop, hα, hδQ, hqQ⟩
  have h := TernaryGoldbach.MinorArcs.typeII_first (α := α) (δ := δ) (T := T) (a := a) (q := q)
    hT hA hqT
  simpa only [Helfgott.U1book, Helfgott.V1book, Helfgott.delta0book, Helfgott.Cxtbook,
    TernaryGoldbach.MinorArcs.U1, TernaryGoldbach.MinorArcs.V1, TernaryGoldbach.MinorArcs.delta0,
    TernaryGoldbach.MinorArcs.Cxt] using h
