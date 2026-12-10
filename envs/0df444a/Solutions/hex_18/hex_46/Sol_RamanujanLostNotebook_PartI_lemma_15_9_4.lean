-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_9_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:51:44.936022+00:00
-- url     : https://prove2.me/submissions/7e115632-736c-48f2-bf98-02f2b2a891ac

import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_09.hex_63.Def_RamanujanLostNotebook_PartI_ch15_ch15V35
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_42.hex_76.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Analytic
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_9_4`

Title: Differential equation on the increasing order-thirty-five branch.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.9.4, p. 362, unnumbered.
Follows from: only in part, from `RNotes.PartI.Chapter15.Entry1591Analytic.squared_derivative`. Entry_15_9_1_Analytic.lean proves (public) `squared_derivative : (v35 x * deriv v35 x)^2 = J x^2 * P (v35 x)` for 0 < x < 1, with J t = t f(t) f(t^5) f(t^7) f(t^35) and P = (1+t-t^2)(1-5t-9t^3-5t^5-t^6); Entry_15_9_1_Real.lean has public `v_hasDerivAt : HasDerivAt v35 (v35 x * D x / x) x` and `deriv_pos_on_branch` (x < qStar). Together they give the node (v' = J sqrt(P)/v);
`entry_of_squared_derivative` derives v35 x * deriv v35 x = J x * sqrt (P (v35 x)) locally but does not export it. Confidence medium-high.
Difference: rnote states a squared identity and the Lambert-series derivative separately; the node's single HasDerivAt with the sqrt requires combining `squared_derivative`, `v_hasDerivAt` (module RNotes.PartI.Chapter15.Entry_15_9_1_Real, theorem Entry1591Real.v_hasDerivAt), `deriv_pos_on_branch` and positivity of P(v35 x) (done inline in `entry_of_squared_derivative`, not exported).
Difference: Domain: node 0 < q < exp(-2π/√35); the sign facts in rnote hold on 0 < x < qStar; `squared_derivative` holds on all 0 < x < 1.
Difference: Form: node `q * F q * F (q^5) * F (q^7) * F (q^35) * sqrt(...) / v` equals rnote `J q * sqrt (P (v35 q)) / v35 q`; `P_expand` gives the expanded polynomial.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 35)) :
    HasDerivAt ch15V35
      (q * ch15F q * ch15F (q ^ 5) * ch15F (q ^ 7) * ch15F (q ^ 35) *
        Real.sqrt ((1 + ch15V35 q - ch15V35 q ^ 2) *
          (1 - 5 * ch15V35 q - 9 * ch15V35 q ^ 3 - 5 * ch15V35 q ^ 5 - ch15V35 q ^ 6)) /
        ch15V35 q) q := by
  change HasDerivAt RNotes.PartI.Chapter15.v35
    (RNotes.PartI.Chapter15.Entry1591Real.J q *
      Real.sqrt (RNotes.PartI.Chapter15.Entry1591Real.P
        (RNotes.PartI.Chapter15.v35 q)) /
      RNotes.PartI.Chapter15.v35 q) q
  have hb : q < RNotes.PartI.Chapter15.Entry1591Real.qStar := hq1
  have h1 := hb.trans RNotes.PartI.Chapter15.Entry1591Real.qStar_lt_one
  have hv := RNotes.PartI.Chapter15.Entry1591Real.v_pos hq0 h1
  have hd := RNotes.PartI.Chapter15.Entry1591Real.deriv_pos_on_branch hq0 hb
  have hj := RNotes.PartI.Chapter15.Entry1591Real.J_pos hq0 h1
  have hs := RNotes.PartI.Chapter15.Entry1591Analytic.squared_derivative q hq0 h1
  have hp : 0 < RNotes.PartI.Chapter15.Entry1591Real.P
      (RNotes.PartI.Chapter15.v35 q) := by
    by_contra! hn
    have hnon := mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg (RNotes.PartI.Chapter15.Entry1591Real.J q)) hn
    have hpos := pow_pos (mul_pos hv hd) 2
    linarith only [hnon, hpos, hs]
  have hr := Real.sqrt_pos.2 hp
  have hs' : (RNotes.PartI.Chapter15.v35 q *
      deriv RNotes.PartI.Chapter15.v35 q)^2 =
      (RNotes.PartI.Chapter15.Entry1591Real.J q *
        Real.sqrt (RNotes.PartI.Chapter15.Entry1591Real.P
          (RNotes.PartI.Chapter15.v35 q)))^2 := by
    rw [mul_pow (RNotes.PartI.Chapter15.Entry1591Real.J q), Real.sq_sqrt hp.le]
    exact hs
  have he : RNotes.PartI.Chapter15.v35 q *
      deriv RNotes.PartI.Chapter15.v35 q =
      RNotes.PartI.Chapter15.Entry1591Real.J q *
        Real.sqrt (RNotes.PartI.Chapter15.Entry1591Real.P
          (RNotes.PartI.Chapter15.v35 q)) := by
    have hf : (RNotes.PartI.Chapter15.v35 q * deriv RNotes.PartI.Chapter15.v35 q -
        RNotes.PartI.Chapter15.Entry1591Real.J q * Real.sqrt (RNotes.PartI.Chapter15.Entry1591Real.P (RNotes.PartI.Chapter15.v35 q))) *
        (RNotes.PartI.Chapter15.v35 q * deriv RNotes.PartI.Chapter15.v35 q +
        RNotes.PartI.Chapter15.Entry1591Real.J q * Real.sqrt (RNotes.PartI.Chapter15.Entry1591Real.P (RNotes.PartI.Chapter15.v35 q))) = 0 := by
      nlinarith only [hs']
    rcases mul_eq_zero.mp hf with h | h
    · exact sub_eq_zero.mp h
    · linarith [mul_pos hv hd, mul_pos hj hr]
  have he' := (eq_div_iff hv.ne').2 (by simpa only [mul_comm] using he :
    deriv RNotes.PartI.Chapter15.v35 q * RNotes.PartI.Chapter15.v35 q =
      RNotes.PartI.Chapter15.Entry1591Real.J q *
        Real.sqrt (RNotes.PartI.Chapter15.Entry1591Real.P
          (RNotes.PartI.Chapter15.v35 q)))
  rw [← he']
  exact (RNotes.PartI.Chapter15.Entry1591Real.v_hasDerivAt hq0 h1).differentiableAt.hasDerivAt
