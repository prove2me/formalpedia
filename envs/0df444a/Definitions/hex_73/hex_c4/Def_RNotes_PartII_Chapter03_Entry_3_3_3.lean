-- Prove2me | Definitions.hex_73.hex_c4.Def_RNotes_PartII_Chapter03_Entry_3_3_3
-- name    : RNotes_PartII_Chapter03_Entry_3_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:19:05.803232+00:00
-- url     : https://prove2.me/theorems/73c40784-5e77-5773-a757-bda5c705dee0
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_3_3
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_3_3 of the rnote repository at 10f18208.

import Definitions.hex_49.hex_09.Def_RNotes_PartII_Chapter03_Entry_3_3_2
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.3.3

Ramanujan defines a bilateral function

`F(x,y) = sum_(k in Z) x^(k^2) y^k`

and rewrites Entry 3.3.2 using square roots of `ab` and `b/a`.  The book
observes that `F(x,y)=f(xy,x/y)`, where `f` is Ramanujan's usual
two-parameter theta function, and thereby reduces the entry to its immediate
predecessor.

Two independent square-root choices are not source-faithful: their signs must
be coordinated so that their product is `b`.  We therefore quantify over one
algebraic root `r` with `r^2=ab` and use `b/r` for the second root.  This
choice has square `b/a`, and replacing `r` by `-r` changes both roots at once.
The resulting theorem holds for every such `r`, so it does not depend on a
principal complex-square-root convention.

The printed assumptions also omit convergence of the two Lambert tails and
allow `n=-1`, although the display contains `1/(n+1)`.  The corrected theorem
inherits the bidisk and denominator conditions of Entry 3.3.2 and adds
`n+1 != 0`.  Its proof is the source's elementary reduction to Entry 3.3.2,
with the theta-product cancellation made explicit.
-/

namespace RNotes.PartII.Chapter03.Entry_3_3_3

open RNotes

/-! ## The source's auxiliary bilateral function -/

/-- The `k`th bilateral term in the function denoted by `F(x,y)` in this
entry.  Integer powers retain the negative-index half literally. -/
noncomputable def FTerm (x y : ℂ) (k : ℤ) : ℂ :=
  x ^ (k ^ 2) * y ^ k

/-- Ramanujan's auxiliary function `F(x,y)=sum_(k in Z) x^(k^2)y^k`. -/
noncomputable def F (x y : ℂ) : ℂ :=
  ∑' k : ℤ, FTerm x y k

/-- Termwise form of the source's observation `F(x,y)=f(xy,x/y)`.  The
nonzero hypotheses are the ordinary-domain requirements for the negative
integer powers and the quotient `x/y`. -/
theorem FTerm_eq_thetaTerm (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (k : ℤ) :
    FTerm x y k = ramanujanThetaTerm (x * y) (x / y) k := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hdiv : x / y ≠ 0 := div_ne_zero hx hy
  have hsq : x ^ 2 = (x * y) * (x / y) := by
    field_simp [hy]
  have hterm := thetaTerm_eq_jacobiTerm_of_sq
    (x * y) (x / y) x hxy hdiv hsq k
  rw [show (x * y) / x = y by field_simp [hx]] at hterm
  unfold FTerm
  rw [hterm]
  ring

/-- Summing the termwise bridge gives exactly the theta conversion stated in
the book; no product theorem or analytic continuation is used here. -/
theorem F_eq_theta (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    F x y = ramanujanTheta (x * y) (x / y) := by
  unfold F ramanujanTheta
  exact tsum_congr (FTerm_eq_thetaTerm x y hx hy)

/-! ## A branch-consistent square-root interpretation -/

/-- With `r^2=ab` and the second root chosen as `b/r`, the numerator `F`
factor becomes `f(a/n,bn)`.  Theta symmetry accounts for the reversed order
produced directly by `F(x,y)=f(xy,x/y)`. -/
theorem branch_first (a b n r : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0)
    (hr : r ^ 2 = a * b) :
    F r (n * (b / r)) = ramanujanTheta (a / n) (b * n) := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hy : n * (b / r) ≠ 0 := mul_ne_zero hn (div_ne_zero hb hr0)
  rw [F_eq_theta r (n * (b / r)) hr0 hy]
  have hforward : r * (n * (b / r)) = b * n := by
    field_simp [hr0]
  have hbackward : r / (n * (b / r)) = a / n := by
    field_simp [hr0, hn, hb]
    rw [hr]
    ring
  rw [hforward, hbackward]
  exact RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm _ _

/-- The first denominator `F` factor becomes `f(-a,-b)` under the same
coordinated square-root choice. -/
theorem branch_second (a b r : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ^ 2 = a * b) :
    F r (-(b / r)) = ramanujanTheta (-a) (-b) := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hy : -(b / r) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb hr0)
  rw [F_eq_theta r (-(b / r)) hr0 hy]
  have hforward : r * (-(b / r)) = -b := by
    field_simp [hr0]
  have hbackward : r / (-(b / r)) = -a := by
    field_simp [hr0, hb]
    rw [hr]
    ring
  rw [hforward, hbackward]
  exact RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm _ _

/-- The remaining denominator factor uses the same root twice and therefore
depends only on `r^2=ab`, becoming `f(nab,1/n)`. -/
theorem branch_third (a b n r : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0)
    (hr : r ^ 2 = a * b) :
    F r (n * r) = ramanujanTheta (n * (a * b)) (1 / n) := by
  have hr0 : r ≠ 0 := by
    intro hz
    have : a * b = 0 := by simpa [hz] using hr.symm
    exact (mul_ne_zero ha hb) this
  have hy : n * r ≠ 0 := mul_ne_zero hn hr0
  rw [F_eq_theta r (n * r) hr0 hy]
  have hforward : r * (n * r) = n * (a * b) := by
    rw [show r * (n * r) = n * r ^ 2 by ring, hr]
  have hbackward : r / (n * r) = 1 / n := by
    field_simp [hr0, hn]
  rw [hforward, hbackward]

/-! ## Printed and corrected statement interfaces -/

/-- The sole size condition printed for `a` and `b` in Entry 3.3.3. -/
def printedDomain (a b : ℂ) : Prop := ‖a * b‖ < 1

/-- The corrected analytic domain inherited from Entry 3.3.2, together with
the missing regularity condition for the displayed factor `1/(n+1)`. -/
def correctedDomain (a b n : ℂ) : Prop :=
  Entry_3_3_2.correctedDomain a b n ∧ n + 1 ≠ 0

/-- The finite q-Pochhammer regularity needed by the underlying Entry 3.3.2
identity. -/
def DenominatorAdmissible (a b n : ℂ) : Prop :=
  Entry_3_3_2.DenominatorAdmissible a b n

/-- The numerator of the theta quotient printed in Entry 3.3.3, interpreted
with the coordinated roots `r` and `b/r`. -/
noncomputable def thetaNumerator (a b n r : ℂ) : ℂ :=
  F r (n * (b / r)) * eulerFunction (a * b) ^ 3

/-- The denominator of the printed theta quotient.  Its dependence on `a`
is carried by the algebraic relation `r^2=ab`, not by this expression. -/
noncomputable def thetaDenominator (b n r : ℂ) : ℂ :=
  n * F r (-(b / r)) * F r (n * r)

/-- Entry 3.3.3 in its literal quotient form, with one branch-consistent
algebraic square root exposed as an argument. -/
noncomputable def statement (a b n r : ℂ) : Prop :=
  thetaNumerator a b n r / thetaDenominator b n r =
    1 / (n + 1) + Entry_3_3_2.firstSeries a b n +
      Entry_3_3_2.secondSeries a b n

/-! ## Source-domain failure -/

/-- The printed condition allows `n=-1`, where the source display contains
the undefined ordinary quotient `1/(n+1)`.  The witness keeps `a` and `b`
strictly inside the unit disk, so this defect is independent of the tail
convergence defect already recorded for Entry 3.3.2. -/
theorem printedDomain_allows_zero_nPlusOne :
    printedDomain (1 / 2) (1 / 2) ∧ ((-1 : ℂ) + 1 = 0) := by
  constructor <;> norm_num [printedDomain, Complex.norm_real]

/-! ## Theta products and the relation to Entry 3.3.2 -/

/-- The bidisk part of the corrected domain implies convergence of every
q-product with base `ab`. -/
theorem norm_base_lt_one {a b n : ℂ} (h : correctedDomain a b n) :
    ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg a) h.1.1 h.1.2.1.le

/-- The three branch-consistent `F` factors are exactly the three theta
factors used in the book's reduction to Entry 3.3.2. -/
theorem theta_bridges (a b n r : ℂ) (h : correctedDomain a b n)
    (hr : r ^ 2 = a * b) :
    F r (n * (b / r)) = ramanujanTheta (a / n) (b * n) ∧
      F r (-(b / r)) = ramanujanTheta (-a) (-b) ∧
      F r (n * r) = ramanujanTheta (n * (a * b)) (1 / n) := by
  exact ⟨branch_first a b n r h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hr,
    branch_second a b r h.1.2.2.1 h.1.2.2.2.1 hr,
    branch_third a b n r h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 hr⟩

/-- Jacobi's triple product converts the printed numerator into the two
shifted factors from Entry 3.3.2 and four Euler factors. -/
theorem thetaNumerator_product (a b n r : ℂ) (h : correctedDomain a b n)
    (hr : r ^ 2 = a * b) :
    thetaNumerator a b n r =
      qPochhammerInfinity (-a / n) (a * b) *
        qPochhammerInfinity (-(b * n)) (a * b) *
        qPochhammerInfinity (a * b) (a * b) ^ 4 := by
  have ha := h.1.2.2.1
  have hb := h.1.2.2.2.1
  have hn := h.1.2.2.2.2
  have htheta := branch_first a b n r ha hb hn hr
  have hprod := ramanujanTheta_eq_thetaProduct
    (a / n) (b * n) (div_ne_zero ha hn) (mul_ne_zero hb hn)
    (by
      have hbase := norm_base_lt_one h
      convert hbase using 1 <;> (try rfl)
      field_simp [hn])
  rw [thetaNumerator, htheta, hprod, ramanujanThetaProduct, eulerFunction]
  have hfirst : -(a / n) = -a / n := by ring
  rw [hfirst]
  have hbase : (a / n) * (b * n) = a * b := by
    field_simp [hn]
  rw [hbase]
  ring

/-- The two printed denominator theta factors become the four denominator
products of Entry 3.3.2, except that `(-1/n;ab)_infinity` still precedes its
one-step shift. -/
theorem thetaDenominator_product (a b n r : ℂ) (h : correctedDomain a b n)
    (hr : r ^ 2 = a * b) :
    thetaDenominator b n r =
      n *
        (qPochhammerInfinity a (a * b) *
          qPochhammerInfinity b (a * b) *
          qPochhammerInfinity (a * b) (a * b)) *
        (qPochhammerInfinity (-(n * (a * b))) (a * b) *
          qPochhammerInfinity (-1 / n) (a * b) *
          qPochhammerInfinity (a * b) (a * b)) := by
  have ha := h.1.2.2.1
  have hb := h.1.2.2.2.1
  have hn := h.1.2.2.2.2
  have hsecond := branch_second a b r ha hb hr
  have hthird := branch_third a b n r ha hb hn hr
  have hprodSecond := ramanujanTheta_eq_thetaProduct
    (-a) (-b) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
    (by simpa only [neg_mul_neg] using norm_base_lt_one h)
  have hprodThird := ramanujanTheta_eq_thetaProduct
    (n * (a * b)) (1 / n) (mul_ne_zero hn (mul_ne_zero ha hb))
    (one_div_ne_zero hn)
    (by
      have hbase := norm_base_lt_one h
      convert hbase using 1 <;> (try rfl)
      field_simp [hn])
  rw [thetaDenominator, hsecond, hthird, hprodSecond, hprodThird,
    ramanujanThetaProduct, ramanujanThetaProduct]
  have hsecondBase : (-a) * (-b) = a * b := by ring
  have hthirdBase : (n * (a * b)) * (1 / n) = a * b := by
    field_simp [hn]
  rw [hsecondBase, hthirdBase]
  ring

/-- The one-step product shift supplies precisely the missing scalar
`(n+1)/n` between the two theta notations. -/
theorem qPochhammer_shift_minus_one_div (a b n : ℂ)
    (h : correctedDomain a b n) :
    qPochhammerInfinity (-1 / n) (a * b) =
      ((n + 1) / n) * qPochhammerInfinity (-(a * b) / n) (a * b) := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-1 / n) (a * b) (norm_base_lt_one h) 1
  rw [show (-1 / n) * (a * b) ^ 1 = -(a * b) / n by ring] at hsplit
  calc
    qPochhammerInfinity (-1 / n) (a * b) =
        (1 - (-1 / n)) * qPochhammerInfinity (-(a * b) / n) (a * b) := by
      simpa [Upstream.finiteQPoch] using hsplit
    _ = ((n + 1) / n) * qPochhammerInfinity (-(a * b) / n) (a * b) := by
      congr 1
      field_simp [h.1.2.2.2.2]
      ring

/-- The four-factor denominator of the Entry 3.3.2 product quotient is
nonzero on the corrected regular locus. -/
theorem sourceProduct_denominator_ne_zero (a b n : ℂ)
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n) :
    qPochhammerInfinity a (a * b) *
          qPochhammerInfinity b (a * b) *
          qPochhammerInfinity (-(n * (a * b))) (a * b) *
          qPochhammerInfinity (-(a * b) / n) (a * b) ≠ 0 := by
  have hbase := norm_base_lt_one h
  have haInf : qPochhammerInfinity a (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch a (a * b) hbase
      (fun j => finiteQPoch_ne_zero_of_norm_lt_one a (a * b) h.1.1 hbase j)
  have hbInf : qPochhammerInfinity b (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch b (a * b) hbase
      (fun j => finiteQPoch_ne_zero_of_norm_lt_one b (a * b) h.1.2.1 hbase j)
  have hnkInf : qPochhammerInfinity (-(n * (a * b))) (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-(n * (a * b))) (a * b) hbase hden.2
  have hknInf : qPochhammerInfinity (-(a * b) / n) (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-(a * b) / n) (a * b) hbase hden.1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero haInf hbInf) hnkInf) hknInf

/-- After the single q-Pochhammer shift, multiplying the printed theta
quotient numerator by `n+1` gives the Entry 3.3.2 product times the printed
theta denominator.  This is equation (3.3.4) in denominator-cleared form. -/
theorem cross_relation (a b n r : ℂ) (h : correctedDomain a b n)
    (hden : DenominatorAdmissible a b n) (hr : r ^ 2 = a * b) :
    (n + 1) * thetaNumerator a b n r =
      Entry_3_3_2.sourceProduct a b n * thetaDenominator b n r := by
  rw [thetaNumerator_product a b n r h hr]
  have hthetaDenominator :
      thetaDenominator b n r =
        (n + 1) *
          (qPochhammerInfinity a (a * b) *
            qPochhammerInfinity b (a * b) *
            qPochhammerInfinity (-(n * (a * b))) (a * b) *
            qPochhammerInfinity (-(a * b) / n) (a * b)) *
          qPochhammerInfinity (a * b) (a * b) ^ 2 := by
    rw [thetaDenominator_product a b n r h hr,
      qPochhammer_shift_minus_one_div a b n h]
    field_simp [h.1.2.2.2.2]
  rw [hthetaDenominator]
  have hsourceDen := sourceProduct_denominator_ne_zero a b n h hden
  unfold Entry_3_3_2.sourceProduct
  calc
    (n + 1) *
          (qPochhammerInfinity (-a / n) (a * b) *
            qPochhammerInfinity (-(b * n)) (a * b) *
            qPochhammerInfinity (a * b) (a * b) ^ 4) =
        (n + 1) *
          (qPochhammerInfinity (-a / n) (a * b) *
            qPochhammerInfinity (-(b * n)) (a * b) *
            qPochhammerInfinity (a * b) (a * b) ^ 2) *
          qPochhammerInfinity (a * b) (a * b) ^ 2 := by ring
    _ = (n + 1) *
          ((qPochhammerInfinity (-a / n) (a * b) *
              qPochhammerInfinity (-(b * n)) (a * b) *
              qPochhammerInfinity (a * b) (a * b) ^ 2) /
            (qPochhammerInfinity a (a * b) *
              qPochhammerInfinity b (a * b) *
              qPochhammerInfinity (-(n * (a * b))) (a * b) *
              qPochhammerInfinity (-(a * b) / n) (a * b)) *
            (qPochhammerInfinity a (a * b) *
              qPochhammerInfinity b (a * b) *
              qPochhammerInfinity (-(n * (a * b))) (a * b) *
              qPochhammerInfinity (-(a * b) / n) (a * b))) *
          qPochhammerInfinity (a * b) (a * b) ^ 2 := by
      rw [div_mul_cancel₀ _ hsourceDen]
    _ = (qPochhammerInfinity (-a / n) (a * b) *
              qPochhammerInfinity (-(b * n)) (a * b) *
              qPochhammerInfinity (a * b) (a * b) ^ 2) /
            (qPochhammerInfinity a (a * b) *
              qPochhammerInfinity b (a * b) *
              qPochhammerInfinity (-(n * (a * b))) (a * b) *
              qPochhammerInfinity (-(a * b) / n) (a * b)) *
          ((n + 1) *
            (qPochhammerInfinity a (a * b) *
              qPochhammerInfinity b (a * b) *
              qPochhammerInfinity (-(n * (a * b))) (a * b) *
              qPochhammerInfinity (-(a * b) / n) (a * b)) *
            qPochhammerInfinity (a * b) (a * b) ^ 2) := by ring

/-- The theta denominator is automatically nonzero under the corrected
domain and the two finite-prefix regularity families. -/
theorem thetaDenominator_ne_zero (a b n r : ℂ)
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n)
    (hr : r ^ 2 = a * b) :
    thetaDenominator b n r ≠ 0 := by
  rw [thetaDenominator_product a b n r h hr]
  have hbase := norm_base_lt_one h
  have haInf : qPochhammerInfinity a (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch a (a * b) hbase
      (fun j => finiteQPoch_ne_zero_of_norm_lt_one a (a * b) h.1.1 hbase j)
  have hbInf : qPochhammerInfinity b (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch b (a * b) hbase
      (fun j => finiteQPoch_ne_zero_of_norm_lt_one b (a * b) h.1.2.1 hbase j)
  have heuler : qPochhammerInfinity (a * b) (a * b) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (a * b) hbase
  have hnkInf : qPochhammerInfinity (-(n * (a * b))) (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-(n * (a * b))) (a * b) hbase hden.2
  have hknInf : qPochhammerInfinity (-(a * b) / n) (a * b) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-(a * b) / n) (a * b) hbase hden.1
  have honeInf : qPochhammerInfinity (-1 / n) (a * b) ≠ 0 := by
    rw [qPochhammer_shift_minus_one_div a b n h]
    exact mul_ne_zero (div_ne_zero h.2 h.1.2.2.2.2) hknInf
  exact mul_ne_zero
    (mul_ne_zero h.1.2.2.2.2 (mul_ne_zero (mul_ne_zero haInf hbInf) heuler))
    (mul_ne_zero (mul_ne_zero hnkInf honeInf) heuler)

/-! ## Registered source relation and corrected theorem -/

/-- The complete source bridge records both the three `F`-to-`f`
conversions and the one-step product normalization relating the display to
Entry 3.3.2. -/
theorem specializationBridges (a b n r : ℂ) (h : correctedDomain a b n)
    (hden : DenominatorAdmissible a b n) (hr : r ^ 2 = a * b) :
    (F r (n * (b / r)) = ramanujanTheta (a / n) (b * n) ∧
      F r (-(b / r)) = ramanujanTheta (-a) (-b) ∧
      F r (n * r) = ramanujanTheta (n * (a * b)) (1 / n)) ∧
      (n + 1) * thetaNumerator a b n r =
        Entry_3_3_2.sourceProduct a b n * thetaDenominator b n r := by
  exact ⟨theta_bridges a b n r h hr, cross_relation a b n r h hden hr⟩

/-- Entry 3.3.3 on its actual ordinary analytic domain, for every
branch-consistent algebraic square root `r` of `ab`.  The proof reuses the
elementary `1psi1` formalization behind Entry 3.3.2; Jacobi's triple product
is used only for the source's stated change of theta notation. -/
theorem correctedIdentity (a b n r : ℂ) (h : correctedDomain a b n)
    (hden : DenominatorAdmissible a b n) (hr : r ^ 2 = a * b) :
    statement a b n r := by
  have hprevious := Entry_3_3_2.correctedIdentity a b n h.1 hden
  unfold Entry_3_3_2.statement at hprevious
  have hcross := cross_relation a b n r h hden hr
  have hthetaDen := thetaDenominator_ne_zero a b n r h hden hr
  unfold statement
  apply (div_eq_iff hthetaDen).2
  apply mul_left_cancel₀ h.2
  rw [hcross, hprevious]
  field_simp [h.2]
  ring

end RNotes.PartII.Chapter03.Entry_3_3_3


