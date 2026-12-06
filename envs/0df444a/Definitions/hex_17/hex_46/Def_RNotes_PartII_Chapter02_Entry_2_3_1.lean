-- Prove2me | Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1
-- name    : RNotes_PartII_Chapter02_Entry_2_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:15:43.450155+00:00
-- url     : https://prove2.me/theorems/1746ff97-217f-5109-87d0-07c1d8f00108
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_3_1
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 53 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_3_1 of the rnote repository at 10f18208.

import Definitions.hex_e9.hex_d8.Def_RNotes_PartII_Chapter02_Entry_2_2_4
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.3.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 2.3.1,
notebook page 37 and printed pages 46--47, records two identities.  In the
chapter convention `|q| < 1`, the local hypothesis is that `a` is arbitrary
and `|b*q| < 1`:

```text
sum n>=0 (a*b)^n q^(n^2) / ((a*q;q)_n (b*q;q)_n)
  = 1 + a * sum n>=1 b^n q^n / (a*q;q)_n,                 (2.3.1)

sum n>=0 (-1)^n a^(2*n) q^(n^2) / (a^2*q^2;q^2)_n
  = 1 - a * sum n>=1 a^n q^n / (-a*q;q)_n.               (2.3.2)
```

The book derives the first formula from a two-upper-parameter limit of
Sears--Thomae (2.1.1).  Its last step rewrites the transformed side as
`(1-b) * sum b^n/(a*q;q)_n` and telescopes.  The finite telescope below
isolates that elementary algebra, including its boundary term.  It also
shows why the printed proof needs care: the auxiliary series directly
converges only in the smaller disk `|b| < 1`, even though the final display
has the larger natural condition `|b*q| < 1`.

The second formula is the exact specialization `(a,b)=(-x,x)` of the first.
The source's printed domain also permits finite denominator poles, so literal
and corrected statements will be kept separate.
-/

namespace RNotes.PartII.Chapter02.Entry_2_3_1

open RNotes
open scoped BigOperators

/-! ## Literal source statements and domains -/

/-- The Chapter 2 base condition under which the q-products converge. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The local condition printed for both displays in Entry 2.3.1.  Notice
that the second display no longer contains `b`; this inherited condition is
therefore insufficient to control its convergence. -/
def printedDomain (_a b q : ℂ) : Prop :=
  chapterDomain q ∧ ‖b * q‖ < 1

/-- Nonvanishing of every finite q-Pochhammer in a denominator family. -/
def DenominatorAdmissible (x q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch x q n ≠ 0

/-- The summand on the left of (2.3.1), exactly in the printed quotient
notation. -/
noncomputable def firstLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * b) ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch (a * q) q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/-- The left series of (2.3.1). -/
noncomputable def firstLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, firstLeftTerm a b q n

/-- The right tail of (2.3.1), reindexed so that its Lean index starts at
zero while its mathematical index starts at one. -/
noncomputable def firstRightTailTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  b ^ (n + 1) * q ^ (n + 1) /
    RNotes.Upstream.finiteQPoch (a * q) q (n + 1)

/-- Equation (2.3.1) with its leading constant displayed separately. -/
noncomputable def firstStatement (a b q : ℂ) : Prop :=
  firstLeftSeries a b q =
    1 + a * ∑' n : ℕ, firstRightTailTerm a b q n

/-- The left summand of the specialized identity (2.3.2). -/
noncomputable def secondLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n

/-- The left series of (2.3.2). -/
noncomputable def secondLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondLeftTerm a q n

/-- The right tail of (2.3.2), again reindexed from the printed lower bound
one to a Lean index beginning at zero. -/
noncomputable def secondRightTailTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (n + 1) * q ^ (n + 1) /
    RNotes.Upstream.finiteQPoch (-a * q) q (n + 1)

/-- Equation (2.3.2), whose convergence requires information about `a*q`
that is absent from the shared printed hypothesis. -/
noncomputable def secondStatement (a q : ℂ) : Prop :=
  secondLeftSeries a q =
    1 - a * ∑' n : ℕ, secondRightTailTerm a q n

/-! ## The elementary finite telescope in the source proof -/

/-- The auxiliary term `d_n=b^n/(a*q;q)_n` used by the book's final
telescoping step.  Keeping it named makes the finite boundary term visible. -/
noncomputable def auxiliaryTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  b ^ n / RNotes.Upstream.finiteQPoch (a * q) q n

/-- One q-Pochhammer recurrence decomposes `(1-b)d_n` into the forward
difference `d_n-d_(n+1)` and the `n+1` term of the right side of (2.3.1).
This is purely finite algebra and uses no convergence assumption. -/
theorem auxiliary_telescope_step (a b q : ℂ)
    (h : DenominatorAdmissible (a * q) q) (n : ℕ) :
    (1 - b) * auxiliaryTerm a b q n =
      auxiliaryTerm a b q n - auxiliaryTerm a b q (n + 1) +
        a * (b ^ (n + 1) * q ^ (n + 1) /
          RNotes.Upstream.finiteQPoch (a * q) q (n + 1)) := by
  rw [auxiliaryTerm, auxiliaryTerm,
    RNotes.Upstream.finiteQPoch_succ]
  have hpow : a * q * q ^ n = a * q ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hfactor : 1 - a * q * q ^ n ≠ 0 := by
    intro hzero
    apply h (n + 1)
    rw [RNotes.Upstream.finiteQPoch_succ, hzero, mul_zero]
  have hfactor' : 1 - a * q ^ (n + 1) ≠ 0 := by
    rw [← hpow]
    exact hfactor
  rw [hpow, pow_succ]
  field_simp [h n, hfactor']
  ring

/-- Summing the local recurrence through `N` leaves exactly the boundary
`d_(N+1)`.  This finite certificate is the rigorous elementary content of
the source's infinite telescope; a later limit theorem must separately prove
that the boundary tends to zero. -/
theorem finite_auxiliary_telescope (a b q : ℂ)
    (h : DenominatorAdmissible (a * q) q) (N : ℕ) :
    (1 - b) * (∑ n ∈ Finset.range N, auxiliaryTerm a b q n) =
      1 - auxiliaryTerm a b q N +
        a * (∑ n ∈ Finset.range N,
          b ^ (n + 1) * q ^ (n + 1) /
            RNotes.Upstream.finiteQPoch (a * q) q (n + 1)) := by
  induction N with
  | zero => simp [auxiliaryTerm]
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih,
        auxiliary_telescope_step a b q h N]
      ring

/-- On the smaller disk `|b|<1`, the auxiliary source series is absolutely
summable.  The inverse q-Pochhammer prefixes are uniformly bounded because
their nonzero infinite-product limit exists. -/
theorem auxiliaryTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1)
    (h : DenominatorAdmissible (a * q) q) :
    Summable (auxiliaryTerm a b q) := by
  have hinf : qPochhammerInfinity (a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq h
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q) q hq hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (a * q) q 0)⁻¹).trans (hC 0)
  have hmajor : Summable (fun n : ℕ => C * ‖b‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [auxiliaryTerm, div_eq_mul_inv, norm_mul, norm_pow]
  calc
    ‖b‖ ^ n * ‖(RNotes.Upstream.finiteQPoch (a * q) q n)⁻¹‖ ≤
        ‖b‖ ^ n * C :=
      mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (norm_nonneg b) n)
    _ = C * ‖b‖ ^ n := by ring

/-- The actual right tail of (2.3.1) already converges on the printed disk
`|b*q|<1`.  This contrast with `auxiliaryTerm_summable` is the precise
analytic mismatch hidden by the source's final telescoping sentence. -/
theorem firstRightTailTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (hbq : ‖b * q‖ < 1)
    (h : DenominatorAdmissible (a * q) q) :
    Summable (firstRightTailTerm a b q) := by
  have hinf : qPochhammerInfinity (a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq h
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q) q hq hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (a * q) q 0)⁻¹).trans (hC 0)
  have hgeom : Summable (fun n : ℕ => ‖b * q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg (b * q)) hbq
  have hshift : Summable (fun n : ℕ => ‖b * q‖ ^ (n + 1)) := by
    simpa [Function.comp_def] using hgeom.comp_injective Nat.succ_injective
  have hmajor : Summable (fun n : ℕ => C * ‖b * q‖ ^ (n + 1)) :=
    hshift.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [firstRightTailTerm, div_eq_mul_inv, norm_mul, norm_mul,
    norm_pow, norm_pow]
  have hnorm : ‖b‖ ^ (n + 1) * ‖q‖ ^ (n + 1) =
      ‖b * q‖ ^ (n + 1) := by
    rw [norm_mul, mul_pow]
  rw [hnorm]
  calc
    ‖b * q‖ ^ (n + 1) *
          ‖(RNotes.Upstream.finiteQPoch (a * q) q (n + 1))⁻¹‖ ≤
        ‖b * q‖ ^ (n + 1) * C :=
      mul_le_mul_of_nonneg_left (hC (n + 1))
        (pow_nonneg (norm_nonneg (b * q)) (n + 1))
    _ = C * ‖b * q‖ ^ (n + 1) := by ring

/-- Under the direct convergence hypothesis `|b|<1`, summing the elementary
step proves the source's auxiliary identity.  The proof explicitly evaluates
the telescoping difference at its initial term `d_0=1`.  This is the exact
last step of the printed proof, including the stronger hypothesis that the
auxiliary series actually needs. -/
theorem auxiliary_tsum_telescope (a b q : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1)
    (h : DenominatorAdmissible (a * q) q) :
    (1 - b) * ∑' n : ℕ, auxiliaryTerm a b q n =
      1 + a * ∑' n : ℕ, firstRightTailTerm a b q n := by
  have haux := auxiliaryTerm_summable a b q hq hb h
  have hbq : ‖b * q‖ < 1 := by
    calc
      ‖b * q‖ = ‖b‖ * ‖q‖ := norm_mul _ _
      _ ≤ ‖b‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg b)
      _ < 1 * 1 := mul_lt_mul_of_pos_right hb zero_lt_one
      _ = 1 := by norm_num
  have hright := firstRightTailTerm_summable a b q hq hbq h
  have hauxShift : Summable (fun n : ℕ => auxiliaryTerm a b q (n + 1)) := by
    simpa [Function.comp_def] using haux.comp_injective Nat.succ_injective
  have hdiff := haux.sub hauxShift
  have hscaled := hright.mul_left a
  calc
    (1 - b) * ∑' n : ℕ, auxiliaryTerm a b q n =
        ∑' n : ℕ, (1 - b) * auxiliaryTerm a b q n := by
      rw [tsum_mul_left]
    _ = ∑' n : ℕ,
        ((auxiliaryTerm a b q n - auxiliaryTerm a b q (n + 1)) +
          a * firstRightTailTerm a b q n) :=
      tsum_congr fun n => auxiliary_telescope_step a b q h n
    _ = (∑' n : ℕ,
          (auxiliaryTerm a b q n - auxiliaryTerm a b q (n + 1))) +
        ∑' n : ℕ, a * firstRightTailTerm a b q n :=
      hdiff.tsum_add hscaled
    _ = ((∑' n : ℕ, auxiliaryTerm a b q n) -
          ∑' n : ℕ, auxiliaryTerm a b q (n + 1)) +
        a * ∑' n : ℕ, firstRightTailTerm a b q n := by
      rw [haux.tsum_sub hauxShift, hright.tsum_mul_left]
    _ = 1 + a * ∑' n : ℕ, firstRightTailTerm a b q n := by
      rw [haux.tsum_eq_zero_add]
      simp [auxiliaryTerm]

/-! ## A finite coefficient certificate for the printed disk -/

/-- Cancelling a smaller inverse power from a larger ordinary power.  This
local helper keeps the exponent bookkeeping in the reciprocal-base form of
the terminating q-Chu identity explicit. -/
private theorem pow_mul_inv_pow (q : ℂ) (hq0 : q ≠ 0) (m n : ℕ)
    (h : n ≤ m) :
    q ^ m * (q⁻¹) ^ n = q ^ (m - n) := by
  rw [inv_pow]
  field_simp [pow_ne_zero n hq0]
  rw [← pow_add]
  congr 1
  omega

/-- Replacing the base of a Gaussian coefficient by its reciprocal produces
the usual rectangular power.  We prove this from Pascal recurrence rather
than importing it as an unaudited formula. -/
theorem gaussianBinomial_inv_base (q : ℂ) (hq0 : q ≠ 0) (N K : ℕ)
    (hK : K ≤ N) :
    q ^ (K * (N - K)) *
        RNotes.Upstream.gaussianBinomial (q⁻¹) N K =
      RNotes.Upstream.gaussianBinomial q N K := by
  induction N generalizing K with
  | zero =>
      have hK0 : K = 0 := by omega
      subst K
      simp
  | succ N ih =>
      cases K with
      | zero => simp
      | succ K =>
          by_cases hKN : K = N
          · subst K
            simp
          · have hKlt : K < N := by omega
            have hK1 : K + 1 ≤ N := by omega
            have hK0 : K ≤ N := by omega
            have hfirst := ih (K + 1) hK1
            have hsecond := ih K hK0
            have hsub : N - K = (N - (K + 1)) + 1 := by omega
            have hmul :
                (K + 1) * (N - K) = K * (N - K) + (N - K) := by
              rw [Nat.add_mul]
              simp
            have hpowFirst :
                q ^ ((K + 1) * (N - K)) =
                  q ^ (K + 1) *
                    q ^ ((K + 1) * (N - (K + 1))) := by
              rw [← pow_add]
              congr 1
              rw [hsub, Nat.mul_add]
              omega
            have hpowSecond :
                q ^ ((K + 1) * (N - K)) * (q⁻¹) ^ (N - K) =
                  q ^ (K * (N - K)) := by
              rw [pow_mul_inv_pow q hq0]
              · congr 1
                rw [hmul, Nat.add_sub_cancel]
              · rw [hmul]
                omega
            have hinvRec :
                RNotes.Upstream.gaussianBinomial (q⁻¹) (N + 1) (K + 1) =
                  RNotes.Upstream.gaussianBinomial (q⁻¹) N (K + 1) +
                    (q⁻¹) ^ (N - K) *
                      RNotes.Upstream.gaussianBinomial (q⁻¹) N K := by
              change
                RNotesQseries.gaussianBinom (q⁻¹) (N + 1) (K + 1) = _
              rfl
            have hpascal :=
              RNotes.Upstream.gaussianBinomial_pascal q N K hK0
            have htargetSub : N + 1 - (K + 1) = N - K := by omega
            rw [htargetSub, hinvRec, hpascal]
            change
              q ^ ((K + 1) * (N - K)) *
                    (RNotes.Upstream.gaussianBinomial (q⁻¹) N (K + 1) +
                      (q⁻¹) ^ (N - K) *
                        RNotes.Upstream.gaussianBinomial (q⁻¹) N K) =
                q ^ (K + 1) *
                    RNotes.Upstream.gaussianBinomial q N (K + 1) +
                  RNotes.Upstream.gaussianBinomial q N K
            calc
              q ^ ((K + 1) * (N - K)) *
                    (RNotes.Upstream.gaussianBinomial (q⁻¹) N (K + 1) +
                      (q⁻¹) ^ (N - K) *
                        RNotes.Upstream.gaussianBinomial (q⁻¹) N K) =
                  q ^ (K + 1) *
                      (q ^ ((K + 1) * (N - (K + 1))) *
                        RNotes.Upstream.gaussianBinomial (q⁻¹) N (K + 1)) +
                    (q ^ ((K + 1) * (N - K)) * (q⁻¹) ^ (N - K)) *
                      RNotes.Upstream.gaussianBinomial (q⁻¹) N K := by
                rw [hpowFirst]
                ring
              _ = q ^ (K + 1) *
                    RNotes.Upstream.gaussianBinomial q N (K + 1) +
                  RNotes.Upstream.gaussianBinomial q N K := by
                rw [hfirst, hpowSecond, hsecond]

/-- Reversing the factors of a scaled q-Pochhammer at reciprocal base turns
the initial segment in q-Chu into the complementary ordinary segment. -/
theorem reversed_scaledFinitePoch (a q : ℂ) (hq0 : q ≠ 0) (s j : ℕ)
    (hj : j ≤ s) :
    Chapter01.Entry_1_3_2.scaledFinitePoch
        1 (-(a * q ^ (s + 1))) (q⁻¹) (s - j) =
      RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) := by
  rw [Chapter01.Entry_1_3_2.scaledFinitePoch,
    finiteQPoch_eq_prod_range,
    ← Finset.prod_range_reflect
      (fun k => 1 - (a * q ^ (j + 2)) * q ^ k) (s - j)]
  apply Finset.prod_congr rfl
  intro k hk
  have hklt : k < s - j := Finset.mem_range.mp hk
  have hkbound : k ≤ s + 1 := by omega
  have hcancel := pow_mul_inv_pow q hq0 (s + 1) k hkbound
  have hexponent :
      j + 2 + (s - j - 1 - k) = s + 1 - k := by omega
  have hqcombine :
      q ^ (j + 2) * q ^ (s - j - 1 - k) = q ^ (s + 1 - k) := by
    rw [← pow_add, hexponent]
  calc
    1 + -(a * q ^ (s + 1)) * (q⁻¹) ^ k =
        1 - a * (q ^ (s + 1) * (q⁻¹) ^ k) := by ring
    _ = 1 - a * q ^ (s + 1 - k) := by rw [hcancel]
    _ = 1 - (a * q ^ (j + 2)) * q ^ (s - j - 1 - k) := by
      rw [← hqcombine]
      ring

/-- The coefficient obtained after expanding `1/(b*q;q)_n` and grouping by
the total power of `b`.  Multiplying through the finite denominator makes its
q-Chu content visible without any infinite-series argument. -/
noncomputable def coefficientPolynomial (a q : ℂ) (s : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (s + 1),
    RNotes.Upstream.gaussianBinomial q s j * a ^ j * q ^ (j * (j + 1)) *
      RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j)

/-- One reversed reciprocal-base q-Chu summand is exactly one summand of the
coefficient polynomial.  The exponent identity
`(s+1)j=(s-j)j+j(j+1)` explains the otherwise surprising quadratic power. -/
theorem reciprocal_qChu_term_eq (a q : ℂ) (hq0 : q ≠ 0) (s j : ℕ)
    (hj : j ≤ s) :
    RNotes.Upstream.gaussianBinomial (q⁻¹) s (s - j) *
          Chapter01.Entry_1_3_2.scaledFinitePoch
            1 (-(a * q ^ (s + 1))) (q⁻¹) (s - j) *
          (a * q ^ (s + 1)) ^ (s - (s - j)) =
      RNotes.Upstream.gaussianBinomial q s j * a ^ j *
          q ^ (j * (j + 1)) *
        RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) := by
  have hsub : s - (s - j) = j := by omega
  have hginv := gaussianBinomial_inv_base q hq0 s (s - j) (by omega)
  have hsym := RNotes.Upstream.gaussianBinomial_symm q s (s - j) (by omega)
  have hssub : s - (s - j) = j := by omega
  rw [hssub] at hginv hsym
  have hgaussian :
      q ^ ((s - j) * j) *
          RNotes.Upstream.gaussianBinomial (q⁻¹) s (s - j) =
        RNotes.Upstream.gaussianBinomial q s j := by
    rw [hginv, hsym]
  have hs : s = (s - j) + j := by omega
  have hsMul : s * j = (s - j) * j + j * j := by
    calc
      s * j = ((s - j) + j) * j := by rw [← hs]
      _ = (s - j) * j + j * j := by ring
  have hexponent :
      (s + 1) * j = (s - j) * j + j * (j + 1) := by
    calc
      (s + 1) * j = s * j + j := by ring
      _ = ((s - j) * j + j * j) + j := by rw [hsMul]
      _ = (s - j) * j + j * (j + 1) := by ring
  have hpowsplit :
      q ^ ((s + 1) * j) =
        q ^ ((s - j) * j) * q ^ (j * (j + 1)) := by
    rw [hexponent, pow_add]
  have hyPower :
      (a * q ^ (s + 1)) ^ j =
        a ^ j * (q ^ ((s - j) * j) * q ^ (j * (j + 1))) := by
    rw [mul_pow, ← pow_mul, hpowsplit]
  rw [reversed_scaledFinitePoch a q hq0 s j hj, hsub, hyPower]
  calc
    RNotes.Upstream.gaussianBinomial (q⁻¹) s (s - j) *
          RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) *
          (a ^ j *
            (q ^ ((s - j) * j) * q ^ (j * (j + 1)))) =
        (q ^ ((s - j) * j) *
            RNotes.Upstream.gaussianBinomial (q⁻¹) s (s - j)) *
          a ^ j * q ^ (j * (j + 1)) *
            RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) := by
      ring
    _ = RNotes.Upstream.gaussianBinomial q s j * a ^ j *
          q ^ (j * (j + 1)) *
            RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j) := by
      rw [hgaussian]

/-- The finite coefficient certificate is a reciprocal-base instance of the
homogeneous terminating q-Chu theorem already proved in the repository. -/
theorem coefficientPolynomial_eq_one_of_ne_zero (a q : ℂ) (hq0 : q ≠ 0)
    (s : ℕ) :
    coefficientPolynomial a q s = 1 := by
  let f : ℕ → ℂ := fun n =>
    RNotes.Upstream.gaussianBinomial (q⁻¹) s n *
      Chapter01.Entry_1_3_2.scaledFinitePoch
        1 (-(a * q ^ (s + 1))) (q⁻¹) n *
      (a * q ^ (s + 1)) ^ (s - n)
  have hchu :=
    FiniteConfluentSears.homogeneous_terminating_qChu
      (q⁻¹) 1 (a * q ^ (s + 1)) s
  have hreflect := Finset.sum_range_reflect f (s + 1)
  have hreflect' :
      (∑ j ∈ Finset.range (s + 1), f (s - j)) =
        ∑ j ∈ Finset.range (s + 1), f j := by
    simpa using hreflect
  have hreversed :
      (∑ j ∈ Finset.range (s + 1), f (s - j)) = 1 := by
    rw [hreflect']
    simpa only [f, one_pow] using hchu
  rw [coefficientPolynomial]
  calc
    (∑ j ∈ Finset.range (s + 1),
        RNotes.Upstream.gaussianBinomial q s j * a ^ j *
          q ^ (j * (j + 1)) *
            RNotes.Upstream.finiteQPoch (a * q ^ (j + 2)) q (s - j)) =
        ∑ j ∈ Finset.range (s + 1), f (s - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjs : j ≤ s := by
        have := Finset.mem_range.mp hj
        omega
      exact (reciprocal_qChu_term_eq a q hq0 s j hjs).symm
    _ = 1 := hreversed

/-- At the exceptional base `q=0`, only the degree-zero summand survives;
thus the same finite certificate holds without dividing by the base. -/
theorem coefficientPolynomial_zero (a : ℂ) (s : ℕ) :
    coefficientPolynomial a 0 s = 1 := by
  have hzero : RNotesQseries.qPochhammer (0 : ℂ) s = 1 := by
    induction s with
    | zero => simp
    | succ s ih =>
        rw [RNotesQseries.qPochhammer_succ, ih]
        simp
  rw [coefficientPolynomial, Finset.sum_eq_single 0]
  · simp [hzero]
  · intro j hj hj0
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    have hexponent : j * (j + 1) ≠ 0 := by positivity
    simp [zero_pow hexponent]
  · simp

/-- The q-Chu coefficient certificate is valid at every complex base.  The
proof uses reciprocal base off zero and the explicit surviving term at zero. -/
theorem coefficientPolynomial_eq_one (a q : ℂ) (s : ℕ) :
    coefficientPolynomial a q s = 1 := by
  by_cases hq0 : q = 0
  · subst q
    exact coefficientPolynomial_zero a s
  · exact coefficientPolynomial_eq_one_of_ne_zero a q hq0 s

/-! ## Absolutely convergent expansion on the printed disk -/

/-- The part of the left summand independent of `(b*q;q)_n`. -/
noncomputable def leftCoreTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * b) ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (a * q) q n

/-- Expanding the reciprocal finite `(b*q;q)_n` by the q-binomial theorem
produces this double-series kernel. -/
noncomputable def expandedDoubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  leftCoreTerm a b q n * qBinomialTerm (q ^ n) q (b * q) m

/-- Quadratic q-decay makes the first axis summable for arbitrary `a*b`; the
only denominator hypothesis concerns the `(a*q;q)_n` prefixes. -/
theorem leftCoreTerm_summable (a b q : ℂ) (hq : chapterDomain q)
    (ha : DenominatorAdmissible (a * q) q) :
    Summable (leftCoreTerm a b q) := by
  have hinf : qPochhammerInfinity (a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq ha
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q) q hq hinf
  have hmajor : Summable (fun n : ℕ =>
      C * (‖a * b‖ ^ n *
        ‖q ^ RNotesQseries.triangular n‖)) :=
    (Chapter01.EntirePochSeries.summable_pow_mul_triangular
      ‖a * b‖ q (norm_nonneg (a * b)) hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hsquare := Chapter01.Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
  rw [leftCoreTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    ‖a * b‖ ^ n * ‖q ^ (n ^ 2)‖ *
          ‖(RNotes.Upstream.finiteQPoch (a * q) q n)⁻¹‖ ≤
        ‖a * b‖ ^ n *
          ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (‖a * b‖ ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The expanded kernel is absolutely summable on exactly the printed disk
`|b*q|<1`.  Uniform bounds for the coefficients with upper parameter `q^n`
avoid imposing the spurious condition `|b|<1`. -/
theorem expandedDoubleTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (hbq : ‖b * q‖ < 1)
    (ha : DenominatorAdmissible (a * q) q) :
    Summable (Function.uncurry (expandedDoubleTerm a b q)) := by
  have hcore := leftCoreTerm_summable a b q hq ha
  obtain ⟨C, hC0, hC⟩ :=
    Chapter01.Entry_1_6_4.exists_power_qBinomialCoefficient_norm_bound q hq
  have hfirst : Summable (fun n : ℕ => C * ‖leftCoreTerm a b q n‖) :=
    hcore.norm.mul_left C
  have hsecond : Summable (fun m : ℕ => ‖b * q‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg (b * q)) hbq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (C * ‖leftCoreTerm a b q p.1‖) * ‖b * q‖ ^ p.2) :=
    hfirst.mul_of_nonneg hsecond
      (fun _ => mul_nonneg hC0 (norm_nonneg _))
      (fun _ => pow_nonneg (norm_nonneg (b * q)) _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  rw [Function.uncurry_apply_pair, expandedDoubleTerm, norm_mul,
    qBinomialTerm, norm_mul, norm_pow]
  calc
    ‖leftCoreTerm a b q n‖ *
          (‖qBinomialCoefficient (q ^ n) q m‖ * ‖b * q‖ ^ m) ≤
        ‖leftCoreTerm a b q n‖ * (C * ‖b * q‖ ^ m) := by
      gcongr
      exact hC n m
    _ = (C * ‖leftCoreTerm a b q n‖) * ‖b * q‖ ^ m := by ring

/-- Summing one row restores the literal left summand through the reciprocal
finite-product q-binomial expansion. -/
theorem expandedDoubleTerm_row (a b q : ℂ) (hq : chapterDomain q)
    (hbq : ‖b * q‖ < 1) (n : ℕ) :
    (∑' m : ℕ, expandedDoubleTerm a b q n m) =
      firstLeftTerm a b q n := by
  have hreciprocal :=
    Chapter01.Entry_1_6_4.reciprocal_finiteQPoch_eq_qBinomialSeries
      (b * q) q n hq hbq
  calc
    (∑' m : ℕ, expandedDoubleTerm a b q n m) =
        leftCoreTerm a b q n * qBinomialSeries (q ^ n) q (b * q) := by
      simp only [expandedDoubleTerm]
      rw [qBinomialSeries, tsum_mul_left]
    _ = leftCoreTerm a b q n *
          (1 / RNotes.Upstream.finiteQPoch (b * q) q n) := by
      rw [hreciprocal]
    _ = firstLeftTerm a b q n := by
      rw [leftCoreTerm, firstLeftTerm]
      ring

/-- The literal left series is the row-wise sum of the absolutely convergent
expanded kernel. -/
theorem firstLeftSeries_eq_expandedDouble (a b q : ℂ)
    (hq : chapterDomain q) (hbq : ‖b * q‖ < 1)
    (ha : DenominatorAdmissible (a * q) q) :
    firstLeftSeries a b q =
      ∑' p : ℕ × ℕ, expandedDoubleTerm a b q p.1 p.2 := by
  have hdouble := expandedDoubleTerm_summable a b q hq hbq ha
  have hiter :
      HasSum (fun n : ℕ => ∑' m : ℕ, expandedDoubleTerm a b q n m)
        (∑' p : ℕ × ℕ, expandedDoubleTerm a b q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [firstLeftSeries]
  calc
    (∑' n : ℕ, firstLeftTerm a b q n) =
        ∑' n : ℕ, ∑' m : ℕ, expandedDoubleTerm a b q n m := by
      exact tsum_congr fun n => (expandedDoubleTerm_row a b q hq hbq n).symm
    _ = ∑' p : ℕ × ℕ, expandedDoubleTerm a b q p.1 p.2 := hiter.tsum_eq

/-- The positive-degree coefficient predicted by the right side of (2.3.1). -/
noncomputable def repairedCoefficient (a b q : ℂ) (s : ℕ) : ℂ :=
  a * b ^ (s + 1) * q ^ (s + 1) /
    RNotes.Upstream.finiteQPoch (a * q) q (s + 1)

/-- A positive-total-degree double summand factors into the predicted
coefficient and one summand of `coefficientPolynomial`. -/
theorem expandedDoubleTerm_totalDegree (a b q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible (a * q) q)
    (s j : ℕ) (hj : j ≤ s) :
    expandedDoubleTerm a b q (j + 1) (s - j) =
      repairedCoefficient a b q s *
        (RNotes.Upstream.gaussianBinomial q s j * a ^ j *
          q ^ (j * (j + 1)) *
            RNotes.Upstream.finiteQPoch
              (a * q ^ (j + 2)) q (s - j)) := by
  have hgaussian :=
    Chapter01.Entry_1_6_4.power_qBinomialCoefficient_eq_gaussian
      q j (s - j) hq
  have hsum : j + (s - j) = s := by omega
  rw [hsum] at hgaussian
  have hsym := RNotes.Upstream.gaussianBinomial_symm q s (s - j) (by omega)
  have hssub : s - (s - j) = j := by omega
  rw [hssub] at hsym
  have hgaussian' :
      qBinomialCoefficient (q ^ (j + 1)) q (s - j) =
        RNotes.Upstream.gaussianBinomial q s j := by
    rw [hgaussian, hsym]
  have hindex : j + 1 + (s - j) = s + 1 := by omega
  have hsplit0 := finiteQPoch_add (a * q) q (j + 1) (s - j)
  have hparameter : (a * q) * q ^ (j + 1) = a * q ^ (j + 2) := by
    rw [pow_succ']
    ring
  have hsplit :
      RNotes.Upstream.finiteQPoch (a * q) q (s + 1) =
        RNotes.Upstream.finiteQPoch (a * q) q (j + 1) *
          RNotes.Upstream.finiteQPoch
            (a * q ^ (j + 2)) q (s - j) := by
    simpa only [hindex, hparameter] using hsplit0
  have htail :
      RNotes.Upstream.finiteQPoch
        (a * q ^ (j + 2)) q (s - j) ≠ 0 := by
    intro hzero
    apply ha (s + 1)
    rw [hsplit, hzero, mul_zero]
  have hapow : a ^ (j + 1) = a * a ^ j := by rw [pow_succ']
  have hbpow : b ^ (j + 1) * b ^ (s - j) = b ^ (s + 1) := by
    rw [← pow_add, hindex]
  have hqexp : (j + 1) ^ 2 + (s - j) = (s + 1) + j * (j + 1) := by
    have hsquare : (j + 1) ^ 2 = j * (j + 1) + (j + 1) := by ring
    rw [hsquare]
    omega
  have hqpow : q ^ ((j + 1) ^ 2) * q ^ (s - j) =
      q ^ (s + 1) * q ^ (j * (j + 1)) := by
    rw [← pow_add, ← pow_add, hqexp]
  have hnumerator :
      a * a ^ j * b ^ (j + 1) * q ^ ((j + 1) ^ 2) *
          RNotes.Upstream.gaussianBinomial q s j * b ^ (s - j) * q ^ (s - j) =
        a * RNotes.Upstream.gaussianBinomial q s j * b ^ (s + 1) *
          q ^ (s + 1) * a ^ j * q ^ (j * (j + 1)) := by
    calc
      a * a ^ j * b ^ (j + 1) * q ^ ((j + 1) ^ 2) *
            RNotes.Upstream.gaussianBinomial q s j * b ^ (s - j) * q ^ (s - j) =
          a * a ^ j * RNotes.Upstream.gaussianBinomial q s j *
            (b ^ (j + 1) * b ^ (s - j)) *
              (q ^ ((j + 1) ^ 2) * q ^ (s - j)) := by ring
      _ = a * RNotes.Upstream.gaussianBinomial q s j * b ^ (s + 1) *
            q ^ (s + 1) * a ^ j * q ^ (j * (j + 1)) := by
        rw [hbpow, hqpow]
        ring
  rw [expandedDoubleTerm, leftCoreTerm, qBinomialTerm, hgaussian',
    repairedCoefficient, mul_pow, mul_pow]
  rw [hapow]
  calc
    (a * a ^ j * b ^ (j + 1) * q ^ ((j + 1) ^ 2) /
          RNotes.Upstream.finiteQPoch (a * q) q (j + 1)) *
        (RNotes.Upstream.gaussianBinomial q s j *
          (b ^ (s - j) * q ^ (s - j))) =
      (a * a ^ j * b ^ (j + 1) * q ^ ((j + 1) ^ 2) *
          RNotes.Upstream.gaussianBinomial q s j * b ^ (s - j) *
            q ^ (s - j)) /
        RNotes.Upstream.finiteQPoch (a * q) q (j + 1) := by ring
    _ = (a * RNotes.Upstream.gaussianBinomial q s j * b ^ (s + 1) *
            q ^ (s + 1) * a ^ j * q ^ (j * (j + 1)) *
              RNotes.Upstream.finiteQPoch
                (a * q ^ (j + 2)) q (s - j)) /
          RNotes.Upstream.finiteQPoch (a * q) q (s + 1) := by
      rw [hnumerator, hsplit]
      field_simp [ha (j + 1), htail]
    _ = (a * b ^ (s + 1) * q ^ (s + 1) /
            RNotes.Upstream.finiteQPoch (a * q) q (s + 1)) *
          (RNotes.Upstream.gaussianBinomial q s j * a ^ j *
            q ^ (j * (j + 1)) *
              RNotes.Upstream.finiteQPoch
                (a * q ^ (j + 2)) q (s - j)) := by ring

/-- The degree-zero antidiagonal consists only of the initial term. -/
theorem expandedDoubleTerm_zero_zero (a b q : ℂ) :
    expandedDoubleTerm a b q 0 0 = 1 := by
  simp [expandedDoubleTerm, leftCoreTerm, qBinomialTerm]

/-- At positive total degree, the `n=0` endpoint vanishes because the upper
q-binomial parameter is `1`. -/
theorem expandedDoubleTerm_zero_succ (a b q : ℂ) (s : ℕ) :
    expandedDoubleTerm a b q 0 (s + 1) = 0 := by
  simp [expandedDoubleTerm, leftCoreTerm, qBinomialTerm,
    Chapter01.Entry_1_6_4.qBinomialCoefficient_one_succ]

/-- Each positive antidiagonal evaluates to the corresponding right-side
coefficient.  This is the precise finite replacement for analytic
continuation in the variable `b`. -/
theorem expandedDoubleTerm_antidiagonal_succ (a b q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible (a * q) q)
    (s : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1),
      expandedDoubleTerm a b q p.1 p.2) = repairedCoefficient a b q s := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [expandedDoubleTerm_zero_succ, add_zero]
  calc
    (∑ j ∈ Finset.range (s + 1),
        expandedDoubleTerm a b q (j + 1) (s + 1 - (j + 1))) =
        ∑ j ∈ Finset.range (s + 1),
          repairedCoefficient a b q s *
            (RNotes.Upstream.gaussianBinomial q s j * a ^ j *
              q ^ (j * (j + 1)) *
                RNotes.Upstream.finiteQPoch
                  (a * q ^ (j + 2)) q (s - j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjs : j ≤ s := by
        have := Finset.mem_range.mp hj
        omega
      have hsub : s + 1 - (j + 1) = s - j := by omega
      rw [hsub, expandedDoubleTerm_totalDegree a b q hq ha s j hjs]
    _ = repairedCoefficient a b q s * coefficientPolynomial a q s := by
      rw [coefficientPolynomial, Finset.mul_sum]
    _ = repairedCoefficient a b q s := by
      rw [coefficientPolynomial_eq_one]
      ring

/-- The coefficient sequence obtained after antidiagonal regrouping, with the
degree-zero constant kept separate from the positive tail. -/
noncomputable def repairedSequence (a b q : ℂ) : ℕ → ℂ
  | 0 => 1
  | s + 1 => repairedCoefficient a b q s

/-- Every antidiagonal of the expanded kernel has the corresponding repaired
coefficient, including the initial degree. -/
theorem expandedDoubleTerm_antidiagonal (a b q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible (a * q) q)
    (k : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, expandedDoubleTerm a b q p.1 p.2) =
      repairedSequence a b q k := by
  cases k with
  | zero =>
      simp [repairedSequence, expandedDoubleTerm_zero_zero]
  | succ s =>
      exact expandedDoubleTerm_antidiagonal_succ a b q hq ha s

/-- The repaired positive coefficient is exactly `a` times the reindexed
right-tail summand from the source statement. -/
theorem repairedCoefficient_eq_rightTail (a b q : ℂ) (s : ℕ) :
    repairedCoefficient a b q s = a * firstRightTailTerm a b q s := by
  rw [repairedCoefficient, firstRightTailTerm]
  ring

/-- The repaired coefficient sequence is summable on the printed disk. -/
theorem repairedSequence_summable (a b q : ℂ)
    (hq : chapterDomain q) (hbq : ‖b * q‖ < 1)
    (ha : DenominatorAdmissible (a * q) q) :
    Summable (repairedSequence a b q) := by
  have hright := firstRightTailTerm_summable a b q hq hbq ha
  have htail : Summable (fun s : ℕ => repairedCoefficient a b q s) :=
    (hright.mul_left a).congr fun s => (repairedCoefficient_eq_rightTail a b q s).symm
  apply (summable_nat_add_iff (f := repairedSequence a b q) 1).1
  simpa [repairedSequence, Nat.add_comm] using htail

/-- Absolute convergence permits regrouping the expanded kernel by total
degree; the finite q-Chu certificate then evaluates every coefficient. -/
theorem expandedDouble_eq_repairedSeries (a b q : ℂ)
    (hq : chapterDomain q) (hbq : ‖b * q‖ < 1)
    (ha : DenominatorAdmissible (a * q) q) :
    (∑' p : ℕ × ℕ, expandedDoubleTerm a b q p.1 p.2) =
      1 + ∑' s : ℕ, repairedCoefficient a b q s := by
  have hdouble := expandedDoubleTerm_summable a b q hq hbq ha
  have hsequence := repairedSequence_summable a b q hq hbq ha
  calc
    (∑' p : ℕ × ℕ, expandedDoubleTerm a b q p.1 p.2) =
        ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          expandedDoubleTerm a b q p.1 p.2 :=
      Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hdouble
    _ = ∑' k : ℕ, repairedSequence a b q k := by
      exact tsum_congr (expandedDoubleTerm_antidiagonal a b q hq ha)
    _ = 1 + ∑' s : ℕ, repairedSequence a b q (s + 1) := by
      rw [hsequence.tsum_eq_zero_add]
      simp [repairedSequence]
    _ = 1 + ∑' s : ℕ, repairedCoefficient a b q s := by
      rfl

/-- Corrected proof of (2.3.1) on its full printed convergence disk.  Unlike
the book's auxiliary telescope, this argument never forms `sum b^n/(a*q;q)_n`:
it expands only the finite reciprocal `(b*q;q)_n`, uses absolute convergence,
and evaluates each finite coefficient by homogeneous terminating q-Chu. -/
theorem regularLocusIdentity (a b q : ℂ)
    (hq : chapterDomain q) (hbq : ‖b * q‖ < 1)
    (ha : DenominatorAdmissible (a * q) q) :
    firstStatement a b q := by
  have hright := firstRightTailTerm_summable a b q hq hbq ha
  rw [firstStatement]
  calc
    firstLeftSeries a b q =
        ∑' p : ℕ × ℕ, expandedDoubleTerm a b q p.1 p.2 :=
      firstLeftSeries_eq_expandedDouble a b q hq hbq ha
    _ = 1 + ∑' s : ℕ, repairedCoefficient a b q s :=
      expandedDouble_eq_repairedSeries a b q hq hbq ha
    _ = 1 + ∑' s : ℕ, a * firstRightTailTerm a b q s := by
      exact congrArg (fun z => 1 + z)
        (tsum_congr (repairedCoefficient_eq_rightTail a b q))
    _ = 1 + a * ∑' s : ℕ, firstRightTailTerm a b q s := by
      rw [hright.tsum_mul_left]

/-! ## The exact specialization producing equation (2.3.2) -/

/-- Pairing the factors with parameters `x` and `-x` changes the base from
`q` to `q^2`.  This generic finite identity is the denominator bridge used
when (2.3.1) is specialized at `(a,b)=(-x,x)`. -/
theorem finiteQPoch_mul_neg (x q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x q n *
        RNotes.Upstream.finiteQPoch (-x) q n =
      RNotes.Upstream.finiteQPoch (x ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have hpow : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [show
        RNotes.Upstream.finiteQPoch x q n * (1 - x * q ^ n) *
            (RNotes.Upstream.finiteQPoch (-x) q n *
              (1 - -x * q ^ n)) =
          (RNotes.Upstream.finiteQPoch x q n *
              RNotes.Upstream.finiteQPoch (-x) q n) *
            ((1 - x * q ^ n) * (1 - -x * q ^ n)) by ring,
        ih, hpow]
      ring

/-- The left summand of (2.3.1) at `(-a,a)` is exactly the printed left
summand of (2.3.2): the sign comes from `(-a^2)^n`, while the two finite
denominators combine by `finiteQPoch_mul_neg`. -/
theorem firstLeftTerm_specialization (a q : ℂ) (n : ℕ) :
    firstLeftTerm (-a) a q n = secondLeftTerm a q n := by
  rw [firstLeftTerm, secondLeftTerm]
  have hpair := finiteQPoch_mul_neg (a * q) q n
  have hneg : -(a * q) = -a * q := by ring
  have hsq : (a * q) ^ 2 = a ^ 2 * q ^ 2 := by ring
  rw [hneg, hsq] at hpair
  rw [show
      RNotes.Upstream.finiteQPoch (-a * q) q n *
          RNotes.Upstream.finiteQPoch (a * q) q n =
        RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n by
      rw [mul_comm]
      exact hpair]
  have hpower : (-a * a) ^ n = (-1 : ℂ) ^ n * a ^ (2 * n) := by
    rw [show -a * a = (-1 : ℂ) * a ^ 2 by ring, mul_pow, pow_mul]
  rw [hpower]

/-- The reindexed right-tail summands specialize without further algebra. -/
theorem firstRightTailTerm_specialization (a q : ℂ) (n : ℕ) :
    firstRightTailTerm (-a) a q n = secondRightTailTerm a q n := by
  rfl

/-- Consequently (2.3.2) is not an independent analytic identity: it is the
literal specialization of (2.3.1) at `(-a,a)`, exactly as the book states. -/
theorem secondStatement_of_firstStatement (a q : ℂ)
    (h : firstStatement (-a) a q) : secondStatement a q := by
  have hleft : firstLeftSeries (-a) a q = secondLeftSeries a q := by
    rw [firstLeftSeries, secondLeftSeries]
    apply tsum_congr
    exact firstLeftTerm_specialization a q
  have hright :
      (∑' n : ℕ, firstRightTailTerm (-a) a q n) =
        ∑' n : ℕ, secondRightTailTerm a q n := by
    apply tsum_congr
    exact firstRightTailTerm_specialization a q
  rw [firstStatement] at h
  rw [secondStatement]
  calc
    secondLeftSeries a q = firstLeftSeries (-a) a q := hleft.symm
    _ = 1 + (-a) *
        ∑' n : ℕ, firstRightTailTerm (-a) a q n := h
    _ = 1 - a * ∑' n : ℕ, secondRightTailTerm a q n := by
      rw [hright]
      ring

/-- The specialization (2.3.2) is valid under the actual convergence
condition `|a*q|<1`; this condition is missing from the inherited printed
hypothesis because the auxiliary parameter `b` no longer occurs. -/
theorem secondRegularLocusIdentity (a q : ℂ)
    (hq : chapterDomain q) (haq : ‖a * q‖ < 1) :
    secondStatement a q := by
  have hden : DenominatorAdmissible (-a * q) q := by
    intro n
    apply Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-a * q) q
    · rw [show -a * q = -(a * q) by ring, norm_neg]
      exact haq
    · exact hq
  apply secondStatement_of_firstStatement a q
  apply regularLocusIdentity (-a) a q hq haq
  simpa only [neg_mul] using hden

/-! ## Explicit failures allowed by the printed domain -/

/-- The printed conditions allow a pole in the `(a*q;q)_n` denominator:
`a=2`, `b=1`, `q=1/2` already kills the prefix of length one. -/
theorem printedDomain_allows_first_denominator_pole :
    printedDomain 2 1 (1 / 2 : ℂ) ∧
      RNotes.Upstream.finiteQPoch (2 * (1 / 2 : ℂ)) (1 / 2) 1 = 0 := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · norm_num [RNotes.Upstream.finiteQPoch]

/-- For the second display, the allowed value `a=-2` likewise kills both
specialized denominator families at the first term. -/
theorem printedDomain_allows_second_denominator_pole :
    printedDomain (-2) 1 (1 / 2 : ℂ) ∧
      RNotes.Upstream.finiteQPoch
        ((-2 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 2) 1 = 0 ∧
      RNotes.Upstream.finiteQPoch
        (-(-2 : ℂ) * (1 / 2 : ℂ)) (1 / 2) 1 = 0 := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  · constructor <;> norm_num [RNotes.Upstream.finiteQPoch]

/-- The printed disk for (2.3.1) is genuinely larger than the disk on which
the source's auxiliary series can be summed directly: `b=3/2`, `q=1/2`
satisfies `|b*q|<1` but not `|b|<1`. -/
theorem printedDomain_does_not_imply_auxiliary_convergence :
    printedDomain 1 (3 / 2) (1 / 2 : ℂ) ∧
      ¬ ‖(3 / 2 : ℂ)‖ < 1 := by
  constructor <;>
    norm_num [printedDomain, chapterDomain, Complex.norm_real]

/-- Formula (2.3.1) therefore has two separate source-domain hazards: its
literal quotient can meet a finite-product pole, and the last auxiliary
telescope in the printed proof is not justified on all of the stated disk. -/
theorem firstPrintedDomainFailures :
    (printedDomain 2 1 (1 / 2 : ℂ) ∧
        RNotes.Upstream.finiteQPoch
          (2 * (1 / 2 : ℂ)) (1 / 2) 1 = 0) ∧
      (printedDomain 1 (3 / 2) (1 / 2 : ℂ) ∧
        ¬ ‖(3 / 2 : ℂ)‖ < 1) := by
  exact ⟨printedDomain_allows_first_denominator_pole,
    printedDomain_does_not_imply_auxiliary_convergence⟩

/-- The inherited hypothesis for (2.3.2) does not control its actual
geometric parameter: with the irrelevant `b=0`, the printed domain permits
`a=2`, `q=3/4`, although `|a*q|=3/2`. -/
theorem printedDomain_does_not_control_second_parameter :
    printedDomain 2 0 (3 / 4 : ℂ) ∧
      ¬ ‖(2 : ℂ) * (3 / 4 : ℂ)‖ < 1 := by
  constructor <;>
    norm_num [printedDomain, chapterDomain, Complex.norm_real]

/-- Formula (2.3.2) inherits both an irrelevant convergence hypothesis and
finite denominator poles.  Its regular theorem instead assumes `|a*q|<1`,
which simultaneously supplies convergence and denominator admissibility. -/
theorem secondPrintedDomainFailures :
    (printedDomain (-2) 1 (1 / 2 : ℂ) ∧
        RNotes.Upstream.finiteQPoch
            ((-2 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 2) 1 = 0 ∧
          RNotes.Upstream.finiteQPoch
            (-(-2 : ℂ) * (1 / 2 : ℂ)) (1 / 2) 1 = 0) ∧
      (printedDomain 2 0 (3 / 4 : ℂ) ∧
        ¬ ‖(2 : ℂ) * (3 / 4 : ℂ)‖ < 1) := by
  exact ⟨printedDomain_allows_second_denominator_pole,
    printedDomain_does_not_control_second_parameter⟩

end RNotes.PartII.Chapter02.Entry_2_3_1


