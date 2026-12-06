-- Prove2me | Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
-- name    : RNotes_PartI_Chapter12_Statements
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:01:46.226408+00:00
-- url     : https://prove2.me/theorems/2e673dad-ecdc-55fe-a34a-a3a84747c45d
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Statements
-- statement:
--   Support module `RNotes.PartI.Chapter12.Statements` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Statements of the rnote repository at 163a232e.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 12: partial-fraction statements

Source: Andrews--Berndt, printed pp.264--281 (PDF pp.267--284).
There are 19 Location-Guide candidate parts.  Entry 12.3.3 is retained as
Ramanujan's printed but divergent first version; Entry 12.3.4 is the book's
separate regularized second version.
-/
namespace RNotes.PartI.Chapter12
open RNotes
open scoped BigOperators

abbrev p := qPochhammerFactor
noncomputable abbrev pinf := qPochhammerInfinity
noncomputable def phi (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n ^ 2)
noncomputable def psi (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2)
noncomputable def theta (a b : ℂ) : ℂ :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)
def domain (q : ℂ) : Prop := ‖q‖ < 1

/- Printed p.264 / PDF p.267. -/
/-- `AB-LN-P1-C12-ENTRY-12.02.01-P01`, (12.2.6). -/
noncomputable def entry_12_2_1 (q c : ℂ) : Prop := domain q ∧ c ≠ 0 →
  pinf q (q ^ 2) / pinf (q ^ 2) (q ^ 2) *
      (∑' n : ℤ, q ^ (2 * n ^ 2 + n) / (1 + c * q ^ (2 * n))) =
    ∑' n : ℕ, (-1 : ℂ) ^ n * p q (q ^ 2) n * q ^ (n ^ 2) /
      (p (-c) (q ^ 2) (n + 1) * p (-(q ^ 2 / c)) (q ^ 2) n)

/-- `AB-LN-P1-C12-ENTRY-12.02.02-P01`, (12.2.9), using the existing
source-faithful domain and bilateral-series definitions. -/
noncomputable def entry_12_2_2 (q c : ℂ) : Prop :=
  Entry_12_2_2.Domain q c → Entry_12_2_2.series q c =
    pinf q q ^ 2 / (pinf c q * pinf (q / c) q)

/- Printed pp.265--268 / PDF pp.268--271. -/
/-- `AB-LN-P1-C12-ENTRY-12.03.01-P01`, (12.3.1). -/
noncomputable def entry_12_3_1 (q : ℂ) : Prop := domain q →
  (∑' n : ℕ, p (-q) (q ^ 2) n * q ^ ((n + 1) ^ 2) / p q (q ^ 2) (n + 1) ^ 2) =
    (1 / psi (-q)) * ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (2 * n ^ 2 + 3 * n + 1) /
      (1 - q ^ (2 * n + 1))

/-- `AB-LN-P1-C12-ENTRY-12.03.02-P01`, (12.3.2). -/
noncomputable def entry_12_3_2 (q a : ℂ) : Prop := domain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * p q (q ^ 2) n * q ^ (n ^ 2) /
      (p (-a) (q ^ 2) (n + 1) * p (-(q ^ 2 / a)) (q ^ 2) n)) -
    (1 + 1 / a) * ∑' n : ℕ, (-1 : ℂ) ^ n * p q (q ^ 2) n * q ^ ((n + 1) ^ 2) /
      (p (-(a*q)) (q ^ 2) (n + 1) * p (-(q/a)) (q ^ 2) (n + 1)) =
    pinf q (q ^ 2) * phi (-q) / (pinf (-a) q * pinf (-(q/a)) q)

/- The book explicitly says the first series on the right diverges.  The
following `Prop` is therefore only a totalized Lean transcription of the
printed display; it is not asserted as a convergent theorem. -/
def entry_12_3_3_printedSeriesDiverges : Bool := true
/-- `AB-LN-P1-C12-ENTRY-12.03.03-P01`, literal first version (12.3.5),
retained with the source-divergence metadata above. -/
noncomputable def entry_12_3_3 (q a : ℂ) : Prop := domain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * p q (q ^ 2) n * q ^ (n ^ 2) /
      (p (-(a*q^2)) (q ^ 2) n * p (-(q^2/a)) (q ^ 2) n)) =
    (∑' n : ℕ, (-1 : ℂ) ^ n * p q (q ^ 2) n /
      (p (-(a*q)) q n * p (-(q/a)) q n)) +
      pinf q (q ^ 2) * phi (-q) / (2 * pinf (-(a*q)) q * pinf (-(q/a)) q)

/-- `AB-LN-P1-C12-ENTRY-12.03.04-P01`, regularized (12.3.7). -/
noncomputable def entry_12_3_4 (q a : ℂ) : Prop := domain q →
  (∑' n : ℕ, (-1 : ℂ) ^ n * p q (q ^ 2) n * q ^ (n ^ 2) /
      (p (-(a*q^2)) (q ^ 2) n * p (-(q^2/a)) (q ^ 2) n)) =
    pinf q (q ^ 2) / (2 * pinf (q ^ 2) (q ^ 2)) *
      (∑' n : ℤ, (1 + 1/a) * (1+a) * q ^ (n*(n+1)/2) /
        ((1+a*q^n)*(1+q^n/a))) +
      pinf q (q ^ 2) * phi (-q) / (2 * pinf (-(a*q)) q * pinf (-(q/a)) q)

/-- `AB-LN-P1-C12-ENTRY-12.03.05-P01`, (12.3.10). -/
noncomputable def entry_12_3_5 (q a : ℂ) : Prop := domain q ∧ a ≠ 0 →
  (∑' n : ℕ, q^(3*n^2)/(p (-a) (q^3) (n+1)*p (-(q^3/a)) (q^3) n)) -
  (∑' n : ℕ, q^(3*n^2+3*n+1)/(p (-(a*q)) (q^3) (n+1)*p (-(q^2/a)) (q^3) (n+1))) -
  (1/a)*(∑' n : ℕ, q^(3*n^2+3*n+1)/(p (-(q/a)) (q^3) (n+1)*p (-(a*q^2)) (q^3) (n+1))) =
    pinf q q ^ 2 / (pinf (q^3) (q^3)*pinf (-a) q*pinf (-(q/a)) q)

/-- `AB-LN-P1-C12-ENTRY-12.03.06-P01`, (12.3.12). -/
noncomputable def entry_12_3_6 (q : ℂ) : Prop := domain q →
  (∑' n : ℕ, q^(3*n^2)/p (-q^3) (q^3) (2*n)) =
    4*(∑' n : ℕ, q^(3*n^2+3*n+1)/(p (-q) (q^3) (n+1)*p (-q^2) (q^3) (n+1))) +
      phi (-q)^2/pinf (q^3) (q^3)

/-- `AB-LN-P1-C12-ENTRY-12.03.07-P01`, (12.3.15). -/
noncomputable def entry_12_3_7 (q a : ℂ) : Prop := domain q ∧ a ≠ 0 →
  1-a*(∑' n : ℕ, q^(6*n^2+6*n+1)/(p (-(a*q)) (q^6) (n+1)*p (-(q^5/a)) (q^6) (n+1))) -
  (1/a)*(∑' n : ℕ, q^(6*n^2+6*n+1)/(p (-(q/a)) (q^6) (n+1)*p (-(a*q^5)) (q^6) (n+1))) -
  (∑' n : ℕ, q^(6*n^2+6*n+2)/(p (-(a*q^3)) (q^6) (n+1)*p (-(q^3/a)) (q^6) (n+1))) =
    pinf (q^2) (q^2)^2/(pinf (q^6) (q^6)*pinf (-(a*q)) (q^2)*pinf (-(q/a)) (q^2))

/-- `AB-LN-P1-C12-ENTRY-12.03.08-P01`, (12.3.18); `r^6=q`. -/
noncomputable def entry_12_3_8 (q r : ℂ) : Prop := domain q ∧ r^6=q →
  (∑' n : ℕ, q^(n^2)/(p r q (n+1)*p (r^5) q n)) = 1/2 + r^2/2 *
    (∑' n : ℕ, q^(n^2+n)/p (r^3) q (n+1)^2) + psi r ^ 2/(2*pinf q q)

/-- `AB-LN-P1-C12-ENTRY-12.03.09-P01`, (12.3.20). -/
noncomputable def entry_12_3_9 (q a : ℂ) : Prop := domain q ∧ a ≠ 0 →
  (1+1/a)*(∑' n : ℕ, p (-q) q (2*n)*q^(n+1)/(p (a*q) (q^2) (n+1)*p (q/a) (q^2) (n+1))) =
    (1/phi (-q))*∑' n : ℕ, (-1:ℂ)^n*(q^((n+1)^2)/(1-a*q^(2*n+1)) + q^((n+1)^2)/(a-q^(2*n+1)))

/- Printed pp.272--279 / PDF pp.275--282. -/
/-- `AB-LN-P1-C12-ENTRY-12.04.01-P01`, (12.4.2).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.4.1, Andrews–Berndt (12.4.2), printed p. 273. The odd-power pole lattice also excludes 
all zeros of theta (-(a*q)) (-(q/a)) by the triple product; phi (-q) is nonzero on the disk. The 
integer powers require q and a nonzero. -/
noncomputable def entry_12_4_1 (q a : ℂ) : Prop :=
  domain q ∧ q ≠ 0 ∧ a ≠ 0 ∧
    (∀ n : ℤ, a * q ^ (2*n+1) ≠ 1) →
  (1 / phi (-q)) *
      (∑' n : ℤ, (-1 : ℂ)^n * q^((n+1)^2) /
        (1-a*q^(2*n+1))) =
    (1 / theta (-(a*q)) (-(q/a))) *
      ∑' n : ℤ, (-1 : ℂ)^n * a^n * q^((n+1)^2) /
        (1-q^(2*n+1))

/-- `AB-LN-P1-C12-ENTRY-12.04.02-P01`, (12.4.3).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.4.2, Andrews–Berndt (12.4.3), printed p. 273. The two parameter-dependent finite 
denominator products are pole-free; the infinite products on the left are numerators, not 
denominators. The disk excludes all zeros of 1+q^(n+1). -/
noncomputable def entry_12_4_2 (q a : ℂ) : Prop :=
  domain q ∧ a ≠ 0 ∧
    (∀ k : ℕ, 1+a*q^(2*k+2) ≠ 0 ∧
      1+q^(2*k+2)/a ≠ 0) →
  pinf (-(a*q)) q * pinf (-(q/a)) q * pinf q q *
    (∑' n : ℕ, (-1 : ℂ)^n *
      RNotes.Upstream.finiteQPoch q (q^2) n * q^(n^2) /
      (RNotes.Upstream.finiteQPoch (-(a*q^2)) (q^2) n *
       RNotes.Upstream.finiteQPoch (-(q^2/a)) (q^2) n)) =
  1 + ∑' n : ℕ,
    (2*(-1 : ℂ)^(n+1) + a^(n+1) + a^(-(n+1 : ℤ))) *
      q^((n+1)*(n+2)/2) / (1+q^(n+1))

/-- `AB-LN-P1-C12-ENTRY-12.04.03-P01`, (12.4.6).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.4.3, Andrews–Berndt (12.4.6), printed p. 274. The four progressions exclude exactly the 
parameter-dependent finite and infinite denominator factor zeros; the remaining (q;q²)_∞ is 
nonzero on the disk. -/
noncomputable def entry_12_4_3 (q a : ℂ) : Prop :=
  domain q ∧ a ≠ 0 ∧
    (∀ k : ℕ, 1+a*q^(4*k) ≠ 0 ∧
      1+q^(4*k+4)/a ≠ 0 ∧
      1-a*q^(2*k+1) ≠ 0 ∧
      1-q^(2*k+1)/a ≠ 0) →
  (∑' n : ℕ, (-1 : ℂ)^n *
    RNotes.Upstream.finiteQPoch (q^2) (q^4) n * q^(2*n^2) /
    (RNotes.Upstream.finiteQPoch (-a) (q^4) (n+1) *
     RNotes.Upstream.finiteQPoch (-(q^4/a)) (q^4) n)) +
  (1+1/a) *
    (∑' n : ℕ, RNotes.Upstream.finiteQPoch (-q) q (2*n) *
      q^(n+1) /
      (RNotes.Upstream.finiteQPoch (a*q) (q^2) (n+1) *
       RNotes.Upstream.finiteQPoch (q/a) (q^2) (n+1))) =
  pinf (-(a*q^2)) (q^4) * pinf (-(q^2/a)) (q^4) * psi q /
    (pinf q (q^2) * pinf (-a) (q^4) *
     pinf (-(q^4/a)) (q^4) * pinf (a*q) (q^2) *
     pinf (q/a) (q^2))

/-- `AB-LN-P1-C12-ENTRY-12.04.04-P01`, (12.4.14).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.4.4, Andrews–Berndt (12.4.14), printed p. 276. Retain the difference of the two 
half-sums and the factor a in the denominator of the theta quotient: these are confirmed by the 
q=0 limit and the nonzero numerical check. The indexed text extraction has a corrupt 
equality/sign and loses this a. All finite and infinite parameter-dependent denominator factors 
are excluded; the theta condition is stated explicitly although it also follows from the first 
four factor conditions. -/
noncomputable def entry_12_4_4 (q a : ℂ) : Prop :=
  domain q ∧ a ≠ 0 ∧
    (∀ k : ℕ, 1+a*q^k ≠ 0 ∧ 1-a*q^k ≠ 0 ∧
      1+q^(k+1)/a ≠ 0 ∧ 1-q^(k+1)/a ≠ 0 ∧
      1+a^2*q^(4*k+1) ≠ 0 ∧
      1+q^(4*k+3)/a^2 ≠ 0) ∧
    theta (-(a^2*q^2)) (-(1/a^2)) ≠ 0 →
  (1/2) *
    (∑' n : ℕ, q^(n^2) /
      (RNotes.Upstream.finiteQPoch (-a) q (n+1) *
       RNotes.Upstream.finiteQPoch (-(q/a)) q n)) -
  (1/2) *
    (∑' n : ℕ, q^(n^2) /
      (RNotes.Upstream.finiteQPoch a q (n+1) *
       RNotes.Upstream.finiteQPoch (q/a) q n)) =
  a *
    (∑' n : ℕ, q^((2*n+1)^2) /
      (RNotes.Upstream.finiteQPoch (-(a^2*q)) (q^4) (n+1) *
       RNotes.Upstream.finiteQPoch (-(q^3/a^2)) (q^4) (n+1))) +
  pinf (q^4) (q^4) * phi q /
    (a * pinf (-(a^2*q)) (q^4) *
     pinf (-(q^3/a^2)) (q^4) *
     theta (-(a^2*q^2)) (-(1/a^2)))

/-- `AB-LN-P1-C12-ENTRY-12.04.05-P01`, (12.4.22).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.4.5, Andrews–Berndt (12.4.22), printed p. 277. The final sum has a PLUS sign. The minus 
sign in the indexed text and previous Lean transcription fails even at q=0: it gives 1/a-1 
instead of 1+1/a. The plus sign also agrees at the nonzero test point. This is a mathematical 
correction; the physical printed sign could not be inspected. -/
noncomputable def entry_12_4_5 (q a : ℂ) : Prop :=
  domain q ∧ a ≠ 0 ∧
    (∀ k : ℕ, 1-a*q^(2*k+1) ≠ 0 ∧
      1-q^(2*k+1)/a ≠ 0) →
  (1+1/a) *
    (∑' n : ℕ, RNotes.Upstream.finiteQPoch (-q) q (2*n) *
      q^n /
      (RNotes.Upstream.finiteQPoch (a*q) (q^2) (n+1) *
       RNotes.Upstream.finiteQPoch (q/a) (q^2) (n+1))) =
  pinf (-q) q / pinf (a*q) (q^2) *
    (∑' n : ℕ, a^(-(n+1 : ℤ)) * q^(2*n*(n+1)) /
      (RNotes.Upstream.finiteQPoch (q/a) (q^2) (n+1) *
       RNotes.Upstream.finiteQPoch q (q^2) (n+1))) +
    ∑' n : ℕ, RNotes.Upstream.finiteQPoch (-q) q n *
      q^n / RNotes.Upstream.finiteQPoch (a*q) (q^2) (n+1)

/- Printed pp.280--281 / PDF pp.283--284. -/
/-- `AB-LN-P1-C12-ENTRY-12.05.01-P01`, (12.5.1).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.5.1, Andrews–Berndt (12.5.1), printed p. 280. All denominator factors are of the form 
1-q^(2*k+1); no exclusion beyond domain q is needed. -/
noncomputable def entry_12_5_1 (q : ℂ) : Prop :=
  domain q →
  (∑' n : ℕ, RNotes.Upstream.finiteQPoch (-(q^2)) (q^2) n *
    q^(n+1) / RNotes.Upstream.finiteQPoch q (q^2) (n+1)) =
  ∑' n : ℕ, RNotes.Upstream.finiteQPoch (-q) (q^2) n *
    q^((n+1)^2) / (RNotes.Upstream.finiteQPoch q (q^2) (n+1))^2

/-- `AB-LN-P1-C12-ENTRY-12.05.02-P01`, (12.5.2).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.5.2, Andrews–Berndt (12.5.2), printed p. 280; the second sum is lambda(q) in (12.5.3). 
The first denominator is (-q^4;q^4)_n squared, NOT a shifted factorial of length 2*n. The 
indexed source explicitly has the square. The disk guarantees every denominator factor and psi 
(-(q^2)) is nonzero. -/
noncomputable def entry_12_5_2 (q : ℂ) : Prop :=
  domain q →
  (∑' n : ℕ, RNotes.Upstream.finiteQPoch (-(q^2)) (q^4) n *
    q^(2*n^2) /
    (RNotes.Upstream.finiteQPoch (-(q^4)) (q^4) n)^2) +
  4 *
    (∑' n : ℕ, RNotes.Upstream.finiteQPoch (-q) q (2*n) *
      q^(n+1) /
      RNotes.Upstream.finiteQPoch (-(q^2)) (q^4) (n+1)) =
  phi q^2 / psi (-(q^2))

/-- `AB-LN-P1-C12-ENTRY-12.05.03-P01`, (12.5.13), printed p.281 /
PDF p.284.  The parameter `r` records the printed square root of `q`, so
the half-integral power is `r ^ (2n+1)^2`, not truncated natural division.
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 12.5.3, Andrews–Berndt (12.5.13), printed p. 283 (the equation number is 12.5.13, not the 
lambda definition 12.5.3). Mathematical correction candidate: the second series on the right 
requires a² in both denominator parameters (-a²q⁴;q⁸) and (-q⁴/a²;q⁸), not a. The indexed source 
has a, which disagrees numerically for generic a: at q=0.3, a=0.7, the residual is 
-0.0000847318161, whereas replacing a by a² in these two factors gives agreement to double 
precision. The correction is further supported by the order-q^7 coefficient discrepancy; the 
original a=1 specialization cannot detect it. A fresh visual source check and an exact proof of 
the generic-a correction are still needed. The two square-root choices for r give the same 
expression, since the prefactor times r^(2*n+1)^2 has even total exponent. All six factor 
progressions are pole-free; the theta conditions are explicit (and redundant by the triple 
product). -/
noncomputable def entry_12_5_3 (q a r : ℂ) : Prop :=
  domain q ∧ a ≠ 0 ∧ r^2 = q ∧
    (∀ k : ℕ, 1+a^2*q^(8*k) ≠ 0 ∧
      1+q^(8*k+8)/a^2 ≠ 0 ∧
      1+a*q^(2*k+1) ≠ 0 ∧
      1+q^(2*k+1)/a ≠ 0 ∧
      1+a^2*q^(8*k+4) ≠ 0 ∧
      1+q^(8*k+4)/a^2 ≠ 0) ∧
    theta (a*q) (q/a) ≠ 0 ∧
    theta (a^2*q^4) (1/a^2) ≠ 0 →
  a *
    (∑' n : ℕ, q^(8*n^2) /
      (RNotes.Upstream.finiteQPoch (-(a^2)) (q^8) (n+1) *
       RNotes.Upstream.finiteQPoch (-(q^8/a^2)) (q^8) n)) =
  r *
    (∑' n : ℕ, r^((2*n+1)^2) /
      (RNotes.Upstream.finiteQPoch (-(a*q)) (q^2) (n+1) *
       RNotes.Upstream.finiteQPoch (-(q/a)) (q^2) (n+1))) +
  q *
    (∑' n : ℕ, q^(2*(2*n+1)^2) /
      (RNotes.Upstream.finiteQPoch (-(a^2*q^4)) (q^8) (n+1) *
       RNotes.Upstream.finiteQPoch (-(q^4/a^2)) (q^8) (n+1))) +
  phi (-(q^4))^2 * pinf (q^4) (q^4) /
    (a * theta (a*q) (q/a) *
      theta (a^2*q^4) (1/a^2))

end RNotes.PartI.Chapter12


