-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_12_3_3_abel
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:28:50.396501+00:00
-- url     : https://prove2.me/submissions/dcc156b5-2035-4942-ae51-100d1fcb81f2

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_ad.hex_cf.Def_RNotes_PartI_Chapter12_Entry_12_3_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_12_3_3_abel`

Title: Abel-summation reading of the printed divergent series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.3, p. 266, eq. (12.3.5).
Follows from: only in part, from `RNotes.PartI.Chapter12.Entry_12_3_3.printed_first_series_not_summable`. Only the conjunct `¬ Summable t` is proved: `printed_first_series_not_summable` (its `printedTerm` is the node's t(n)). The Abel statement for `∑ t(n) x^n` is not in rnote: `abel_regularization` (12.3.6) is the limit of a different regularized series with extra factors (αq;q)_n/(q;q)_n, and `Entry_12_3_4.entry_12_3_4` (12.3.7) gives the convergent form of the
same identity. Confidence high that this is the closest rnote content; the Statements.lean def `entry_12_3_3` is the literal divergent tsum equation, not a proof.
Difference: rnote proves only `¬ Summable (printedTerm q a)` under `Domain q a := ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)`; the node does not assume `q ≠ 0` (the case q = 0 needs a direct argument) and the orbit condition follows from the node's `hd0`/`hd1`.
Difference: The conjuncts `Summable s0`, `∀ x ∈ [0,1), Summable (t n * x^n)` and the `Tendsto` Abel limit to `∑ s0 - (q;q^2)_∞ φ(-q) / (2 (-aq;q)_∞ (-q/a;q)_∞)` are not stated in rnote; `abel_regularization` concerns ∑ (-1)^n (αq;q)_n (q;q^2)_n α^n / ((q;q)_n (-αaq;q)_n (-αq/a;q)_n) with a bilateral-sum limit, so connecting it to the node's Abel limit of t(n) x^n would need new work (with `Entry_12_3_4.entry_12_3_4` it gives the value but not the
Abel regularization of t(n) x^n).
Difference: rnote `poch`/`Upstream.finiteQPoch` is the recursive finite q-Pochhammer symbol and `pinf` is `qPochhammerInfinity`; platform `qPoch` is a `Finset.range` product and `qPochInf` the same infinite product (agree by `RNotes.finiteQPoch_eq_prod_range`; names only).
Difference: rnote `ramPhi` has the same formula as platform `thetaPhi` (name only).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution
    (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, qPoch ((-a) * (q ^ 2)) (q ^ 2) n * qPoch (-(q ^ 2) / a) (q ^ 2) n ≠ 0)
    (hd1 : ∀ n : ℕ, qPoch ((-a) * q) q n * qPoch (-q / a) q n ≠ 0)
    (hd2 : qPochInf ((-a) * q) q * qPochInf (-q / a) q ≠ 0) :
    let s0 : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
        (qPoch ((-a) * (q ^ 2)) (q ^ 2) n * qPoch (-(q ^ 2) / a) (q ^ 2) n)
    let t : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n / (qPoch ((-a) * q) q n * qPoch (-q / a) q n)
    Summable s0 ∧ ¬ Summable t ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n : ℕ => t n * (x : ℂ) ^ n)) ∧
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, t n * (x : ℂ) ^ n)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((∑' n : ℕ, s0 n) -
          qPochInf q (q ^ 2) * thetaPhi (-q) /
            (2 * qPochInf ((-a) * q) q * qPochInf (-q / a) q))) := by
  have hp (x Q : ℂ) (n : ℕ) : qPoch x Q n = RNotes.Upstream.finiteQPoch x Q n :=
    (RNotes.finiteQPoch_eq_prod_range x Q n).symm
  have hi (x Q : ℂ) : qPochInf x Q = RNotes.qPochhammerInfinity x Q := rfl
  have hphi (x : ℂ) : thetaPhi x = RNotes.PartI.Chapter12.PF.ramPhi x := rfl
  have h0 : ∀ n : ℕ,
      RNotes.PartI.Chapter12.PF.poch (-(a*q^2)) (q^2) n *
      RNotes.PartI.Chapter12.PF.poch (-(q^2/a)) (q^2) n ≠ 0 := by
    intro n
    simpa only [hp,RNotes.PartI.Chapter12.PF.poch,neg_mul,neg_div] using hd0 n
  have h1 : ∀ n : ℕ,
      RNotes.PartI.Chapter12.PF.poch (-(a*q)) q n *
      RNotes.PartI.Chapter12.PF.poch (-(q/a)) q n ≠ 0 := by
    intro n
    simpa only [hp,RNotes.PartI.Chapter12.PF.poch,neg_mul,neg_div] using hd1 n
  have h2 : RNotes.PartI.Chapter12.PF.pinf (-(a*q)) q *
      RNotes.PartI.Chapter12.PF.pinf (-(q/a)) q ≠ 0 := by
    simpa only [hi,RNotes.PartI.Chapter12.PF.pinf,neg_mul,neg_div] using hd2
  simpa only [hp,hi,hphi,RNotes.PartI.Chapter12.PF.poch,
    RNotes.PartI.Chapter12.PF.pinf,neg_mul,neg_div] using
      RNotes.PartI.Chapter12.Entry_12_3_3.fixed_abel_regularization q hq a ha h0 h1 h2
