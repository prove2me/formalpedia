-- Prove2me | Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
-- name    : RNotes_Foundation_RamanujanThetaProduct
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:06:02.2629+00:00
-- url     : https://prove2.me/theorems/73f574a5-d744-5179-9757-5f873d8eaaa3
-- title:
--   Lost Notebook formalization support module Foundation.RamanujanThetaProduct
-- statement:
--   Support module `RNotes.Foundation.RamanujanThetaProduct` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.RamanujanThetaProduct of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_77.hex_97.Def_RNotes_Upstream_JacobiTripleProduct

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Direct Jacobi triple product for Ramanujan's `f(a,b)`

The public representation stays in the direct two-parameter notation.  A
square root of `a*b` is chosen only inside the proof that transports the
audited `q,z` Jacobi triple product; the term and product calculations
eliminate that choice.
-/

namespace RNotes

/-- The direct q-Pochhammer product attached to Ramanujan's `f(a,b)`. -/
noncomputable def ramanujanThetaProduct (a b : ℂ) : ℂ :=
  qPochhammerInfinity (-a) (a * b) *
    qPochhammerInfinity (-b) (a * b) *
      qPochhammerInfinity (a * b) (a * b)

theorem thetaTerm_eq_jacobiTerm_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) (n : ℤ) :
    ramanujanThetaTerm a b n = (a / r) ^ n * r ^ (n ^ 2) := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hchoose : ∀ m : ℕ, 2 * Nat.choose m 2 + m = m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hs : Nat.choose (Nat.succ m) 2 = Nat.choose m 2 + m := by
          simpa [Nat.succ_eq_add_one] using choose_two_succ m
        rw [hs]
        calc
          2 * (Nat.choose m 2 + m) + (m + 1) =
              (2 * Nat.choose m 2 + m) + (2 * m + 1) := by omega
          _ = m ^ 2 + (2 * m + 1) := by rw [ih]
          _ = (m + 1) ^ 2 := by ring
  cases n with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, ramanujanThetaTerm_natCast,
        thetaNatTerm, zpow_natCast]
      have hz :
          ((n : ℤ) ^ 2) = ((2 * Nat.choose n 2 + n : ℕ) : ℤ) := by
        exact_mod_cast (hchoose n).symm
      rw [hz, zpow_natCast]
      rw [div_pow, pow_add, pow_mul, hr, mul_pow]
      field_simp [hr0]
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
      rw [ramanujanThetaTerm_neg_natCast]
      simp only [thetaNatTerm, zpow_neg, zpow_natCast, inv_mul_eq_div]
      have hz :
          (-((n + 1 : ℕ) : ℤ)) ^ 2 =
            ((2 * Nat.choose (n + 1) 2 + (n + 1) : ℕ) : ℤ) := by
        rw [neg_sq]
        exact_mod_cast (hchoose (n + 1)).symm
      rw [hz, zpow_natCast]
      rw [pow_add r (2 * Nat.choose (n + 1) 2) (n + 1),
        pow_mul r 2 (Nat.choose (n + 1) 2), hr, div_pow, mul_pow]
      field_simp [ha, hr0]
      rw [← pow_mul r (n + 1) 2, Nat.mul_comm (n + 1) 2,
        pow_mul r 2 (n + 1), hr, mul_pow]
      ring

theorem jacobiProductNatFactor_eq_thetaProductFactor_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) (n : ℕ) :
    RNotesQseries.PartI.Ch02.jacobiProductNatFactor r (a / r) n =
      qPochhammerFactor (-a) (a * b) n *
        qPochhammerFactor (-b) (a * b) n *
          qPochhammerFactor (a * b) (a * b) n := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  simp only [RNotesQseries.PartI.Ch02.jacobiProductNatFactor,
    RNotesQseries.PartI.Ch02.jacobiProductEvenFactor,
    RNotesQseries.PartI.Ch02.jacobiProductOddFactor,
    qPochhammerFactor]
  have heven : r ^ (2 * (n + 1)) = (a * b) ^ (n + 1) := by
    rw [pow_mul, hr]
  have hodd : r ^ (2 * (n + 1) - 1) = r * (a * b) ^ n := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      pow_add, pow_mul, hr]
    ring
  rw [heven, hodd]
  field_simp [ha, hr0]
  rw [hr]
  ring

theorem jacobiInfiniteProduct_eq_thetaProduct_of_sq
    (a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a * b‖ < 1) (hr : r ^ 2 = a * b) :
    RNotes.Upstream.jacobiInfiniteProduct r (a / r) =
      ramanujanThetaProduct a b := by
  have h1 : Multipliable (qPochhammerFactor (-a) (a * b)) :=
    (qPochhammer_converges (-a) (a * b) hab).multipliable
  have h2 : Multipliable (qPochhammerFactor (-b) (a * b)) :=
    (qPochhammer_converges (-b) (a * b) hab).multipliable
  have h3 : Multipliable (qPochhammerFactor (a * b) (a * b)) :=
    (qPochhammer_converges (a * b) (a * b) hab).multipliable
  rw [RNotes.Upstream.jacobiInfiniteProduct_eq_tprod_natFactor,
    ramanujanThetaProduct, qPochhammerInfinity, qPochhammerInfinity,
    qPochhammerInfinity]
  calc
    (∏' n : ℕ,
        RNotesQseries.PartI.Ch02.jacobiProductNatFactor r (a / r) n) =
        ∏' n : ℕ,
          (qPochhammerFactor (-a) (a * b) n *
            qPochhammerFactor (-b) (a * b) n) *
              qPochhammerFactor (a * b) (a * b) n := by
      apply tprod_congr
      intro n
      rw [jacobiProductNatFactor_eq_thetaProductFactor_of_sq a b r ha hb hr n]
    _ = ((∏' n : ℕ, qPochhammerFactor (-a) (a * b) n) *
          ∏' n : ℕ, qPochhammerFactor (-b) (a * b) n) *
            ∏' n : ℕ, qPochhammerFactor (a * b) (a * b) n := by
      rw [(h1.mul h2).tprod_mul h3, h1.tprod_mul h2]

/--
Jacobi's triple product in the direct `f(a,b)` notation, on the nondegenerate
locus.  Degenerate parameter formulas are kept separate.
-/
theorem ramanujanTheta_eq_thetaProduct
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b = ramanujanThetaProduct a b := by
  rcases IsAlgClosed.exists_pow_nat_eq (a * b) (by norm_num : 0 < 2) with
    ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hrnorm : ‖r‖ < 1 := by
    have hsq : ‖r‖ ^ 2 < 1 := by
      rw [← norm_pow, hr]
      exact hab
    have habs : |‖r‖| < 1 := (sq_lt_one_iff_abs_lt_one ‖r‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg r)] using habs
  have hz : a / r ≠ 0 := div_ne_zero ha hr0
  calc
    ramanujanTheta a b = RNotes.Upstream.jacobiInfiniteSeries r (a / r) := by
      unfold ramanujanTheta RNotes.Upstream.jacobiInfiniteSeries
        RNotesQseries.PartI.Ch02.jacobiInfiniteSeries
      apply tsum_congr
      intro n
      exact thetaTerm_eq_jacobiTerm_of_sq a b r ha hb hr n
    _ = RNotes.Upstream.jacobiInfiniteProduct r (a / r) :=
      (RNotes.Upstream.jacobiTripleProduct r (a / r) hrnorm hz).symm
    _ = ramanujanThetaProduct a b :=
      jacobiInfiniteProduct_eq_thetaProduct_of_sq a b r ha hb hab hr

end RNotes


