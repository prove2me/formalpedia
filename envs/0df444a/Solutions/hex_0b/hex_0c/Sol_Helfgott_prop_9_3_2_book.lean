-- Prove2me | solution 1 for Helfgott.prop_9_3_2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T05:43:18.290669+00:00
-- url     : https://prove2.me/submissions/04199993-3ad6-4369-99e8-42c1367c6b73

import Mathlib
import Definitions.hex_9c.hex_88.Def_Helfgott_GRH
import Definitions.hex_1b.hex_ce.Def_Helfgott_ExplicitBound
import Definitions.hex_76.hex_5c.Def_Helfgott_ZetaBound
import Definitions.hex_27.hex_41.Def_Helfgott_Prop932C
open Real MeasureTheory FourierTransform
open scoped BigOperators ArithmeticFunction.vonMangoldt
open TernaryGoldbach
open TernaryGoldbach.MajorArcs
open TernaryGoldbach.Helfgott

theorem solution {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (phiPos u : ℂ)) (-δ) * x else 0)‖ ≤ err932N q T0 δ x * x :=
  TernaryGoldbach.MajorArcs.prop_9_3_2 hx δ χ hχ hT0 hG
