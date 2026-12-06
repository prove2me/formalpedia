-- Prove2me | Definitions.hex_c2.hex_a5.Def_RNotes_PartI_Chapter02_Entry_2_6_1
-- name    : RNotes_PartI_Chapter02_Entry_2_6_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:00:31.787631+00:00
-- url     : https://prove2.me/theorems/c2a5e05f-1d52-52ca-ba9c-a8b5fd092f52
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_6_1
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_6_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_6_1 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_a1.hex_f0.Def_RNotes_PartI_Chapter02_RRSmallBounds
import Definitions.hex_4a.hex_68.Def_RNotes_PartI_Chapter02_T2ProductBounds
import Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.6.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 79
(one-based PDF page 89); lost notebook p. 208.  The parameter `t₂` is from
Theorem 2.5.1, printed page 77 (PDF page 87).
Candidates: `AB-LN-P1-C02-ENTRY-02.06.01-P01` (part (i)) and `-P02` (part (ii)).

Note: The refutation proof `not_literalStatement` is complete (Q16944, Q16979).
The restricted-range theorems `part01_of_le` and `part02_of_le` are still incomplete.

Verbatim (rendered pages read by eye):

    Theorem 2.5.1. Let  t₂ := t₂(q) := q^{1/5} χ(-q^{1/5})/χ(-q^5) ...

    Entry 2.6.1 (p. 208). Let t₂ be given in Theorem 2.5.1. Then
      (i)  R(q) = 1/(4t₂) · ( (1 + t₂(√5+1)/2) √(1-t₂)
                               - √((1-t₂)(1 + t₂(√5+1)/2)^2 - 2t₂(√5+1)) )
                         × ( -(1 - t₂(√5-1)/2) √(1-t₂)
                               + √((1-t₂)(1 - t₂(√5-1)/2)^2 + 2t₂(√5-1)) ),
      (ii) R(q^2) = 1/(4t₂^2) · ( (1 - t₂(√5+1)/2) √(1-t₂)
                               - √((1-t₂)(1 + t₂(√5+1)/2)^2 - 2t₂(√5+1)) )
                         × ( -(1 + t₂(√5-1)/2) √(1-t₂)
                               + √((1-t₂)(1 - t₂(√5-1)/2)^2 + 2t₂(√5-1)) ).

No domain is printed; the real interval `0 < q < 1` is used (positive real
fractional powers).

## Numerical check (mpmath, 30--40 digits; continued fraction depth 400)

Residuals of (i), (ii): ≤ 1.5e-30 at q = 1e-8, 1e-5, 1e-4, 1e-3, 3e-3, 6e-3,
1e-2, 0.011, 0.0117; but 0.086 / 0.076 at q = 0.02, 0.256 / 0.229 at q = 0.05,
0.394 / 0.362 at q = 0.1, 0.60 / 0.59 at q = 0.37.
Verdict for the literal statement on `0 < q < 1`: FALSE.

Diagnosis.  The proof (pp. 79--81) rests on Theorem 2.5.1(iv),
`s₂ = (1 - 2t - 2t^2 + t^3 + √(1 - 4t - 10t^3 - 4t^5 + t^6))/2`, which has the same
branch defect: `t₂(q)` increases from 0 to its maximum (≈ 0.2218, where
`1 - 4t - 10t^3 - 4t^5 + t^6 = 0`) and then decreases, while `s₂` continues along
the other root of the quartic (2.5.10) (which itself holds for all tested q).
The crossover is at `q* = exp(-π√2) ≈ 0.0117620` (bisection 0.01176198053,
closed form 0.01176198053).  Entry 2.6.1 holds on `0 < q ≤ q*` and fails beyond.

The file records the literal statement with its refutation, the exact-range
version, and the near-zero version.

## Refutation proof (Q16944, Q16979)

At q = 1/20:
- t₂(1/20) < 1/5 (via T2ProductBounds)
- rhs1(t) < 1/2 for 0 < t < 1/5 (via scalar radical bounds)
- R(1/20) > 1/2 (via RRSmallBounds.R_lower)

Thus R(1/20) ≠ rhs1(t₂(1/20)), contradicting the literal statement.
-/

set_option linter.unusedSimpArgs false

namespace RNotes.PartI.Chapter02.Entry_2_6_1

open Filter RNotes.PartI.Chapter02

/-- `t₂(q) = q^{1/5} χ(-q^{1/5})/χ(-q^5)`, Theorem 2.5.1. -/
noncomputable def t2 (q : ℝ) : ℝ :=
  q ^ ((1 : ℝ) / 5) * chi (-(q ^ ((1 : ℝ) / 5))) / chi (-q ^ 5)

/-- Right-hand side of Entry 2.6.1 (i) as a function of `t = t₂`. -/
noncomputable def rhs1 (t : ℝ) : ℝ :=
  1 / (4 * t) *
    ((1 + t * ((Real.sqrt 5 + 1) / 2)) * Real.sqrt (1 - t)
      - Real.sqrt ((1 - t) * (1 + t * ((Real.sqrt 5 + 1) / 2)) ^ 2
          - 2 * t * (Real.sqrt 5 + 1))) *
    (-(1 - t * ((Real.sqrt 5 - 1) / 2)) * Real.sqrt (1 - t)
      + Real.sqrt ((1 - t) * (1 - t * ((Real.sqrt 5 - 1) / 2)) ^ 2
          + 2 * t * (Real.sqrt 5 - 1)))

/-- Right-hand side of Entry 2.6.1 (ii) as a function of `t = t₂`. -/
noncomputable def rhs2 (t : ℝ) : ℝ :=
  1 / (4 * t ^ 2) *
    ((1 - t * ((Real.sqrt 5 + 1) / 2)) * Real.sqrt (1 - t)
      - Real.sqrt ((1 - t) * (1 + t * ((Real.sqrt 5 + 1) / 2)) ^ 2
          - 2 * t * (Real.sqrt 5 + 1))) *
    (-(1 + t * ((Real.sqrt 5 - 1) / 2)) * Real.sqrt (1 - t)
      + Real.sqrt ((1 - t) * (1 - t * ((Real.sqrt 5 - 1) / 2)) ^ 2
          + 2 * t * (Real.sqrt 5 - 1)))

/-- Scalar bounds for √5 and golden ratio components. -/
private theorem sqrt5_bounds : (2:ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · -- 2 < sqrt 5
    have h : (2:ℝ)^2 < 5 := by norm_num
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show 0 ≤ 5 by norm_num)]
  · -- sqrt 5 < 3
    have h : 5 < (3:ℝ)^2 := by norm_num
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show 0 ≤ 5 by norm_num)]

private theorem phi_bounds : (1:ℝ) < (Real.sqrt 5 + 1) / 2 ∧ (Real.sqrt 5 + 1) / 2 < 2 := by
  have hlo := sqrt5_bounds.1
  have hhi := sqrt5_bounds.2
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem psi_bounds : (0:ℝ) < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 - 1) / 2 < 1 := by
  have hlo := sqrt5_bounds.1
  have hhi := sqrt5_bounds.2
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- For 0 < t < 1/5, the first RHS satisfies rhs1(t) < 1/2. -/
private theorem rhs1_lt_half_of_t_small
    (t : ℝ) (ht : 0 < t) (ht5 : t < 1/5) :
    rhs1 t < 1/2 := by
  -- Use the existing radical certificate rather than repeating its algebra.
  have hbridge : rhs1 t = T2Radicals.rad1 t := by
    have hX : T2Radicals.X t = (1 - t) *
        (1 + t * ((Real.sqrt 5 + 1) / 2))^2 -
        2 * t * (Real.sqrt 5 + 1) := by
      unfold T2Radicals.X T2Radicals.a
      ring
    have hY : T2Radicals.Y t = (1 - t) *
        (1 - t * ((Real.sqrt 5 - 1) / 2))^2 +
        2 * t * (Real.sqrt 5 - 1) := by
      unfold T2Radicals.Y T2Radicals.b
      ring
    unfold rhs1 T2Radicals.rad1 T2Radicals.x T2Radicals.y
    rw [hX, hY]
    unfold T2Radicals.j T2Radicals.k T2Radicals.a T2Radicals.b T2Radicals.c
    ring
  have ht2 : t^2 ≤ (1/5 : ℝ)^2 :=
    pow_le_pow_left₀ ht.le ht5.le 2
  have ht3 : t^3 ≤ (1/5 : ℝ)^3 :=
    pow_le_pow_left₀ ht.le ht5.le 3
  have ht5pow : t^5 ≤ (1/5 : ℝ)^5 :=
    pow_le_pow_left₀ ht.le ht5.le 5
  have ht6 : 0 ≤ t^6 := pow_nonneg ht.le 6
  have hd : 0 ≤ T2Algebra.D t := by
    unfold T2Algebra.D
    nlinarith only [ht5, ht3, ht5pow, ht6]
  have hthird : t ≤ 1/3 := by linarith only [ht5]
  obtain ⟨hpos, _, hinv, _⟩ := T2Radicals.radical_data t ht hthird hd
  have hgt : (3/2 : ℝ) < 1 / T2Radicals.rad1 t - T2Radicals.rad1 t := by
    rw [hinv]
    apply (lt_div_iff₀ (show 0 < 2*t by positivity)).2
    have ht3nonneg : 0 ≤ t^3 := pow_nonneg ht.le 3
    have hsqrt : 0 ≤ Real.sqrt (T2Algebra.D t) := Real.sqrt_nonneg _
    nlinarith only [ht5, ht2, ht3nonneg, hsqrt]
  rw [hbridge]
  by_contra! hge
  have hle : 1 / T2Radicals.rad1 t ≤ 2 := by
    apply (div_le_iff₀ hpos).2
    linarith only [hge]
  linarith only [hge, hle, hgt]

/-- t2 equals the local definition in T2ProductBounds. -/
private theorem t2_eq_local (q : ℝ) : t2 q = T2ProductBounds.t2_local q := by
  simp [t2, T2ProductBounds.t2_local]

/-- Witness: t₂(1/20) < 1/5. -/
private theorem witness_t_small : t2 (1/20 : ℝ) < 1/5 := by
  rw [t2_eq_local]
  exact T2ProductBounds.t2_small_at_1_20

/-- t₂(q) > 0 for 0 < q < 1. -/
private theorem t2_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < t2 q := by
  let r := q ^ ((1 : ℝ) / 5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one (by linarith) hq1 (by norm_num)
  have h_chi_r : 0 < chi (-r) := by
    simp only [chi_neg]
    have h_r : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
    have h_r2 : |r ^ 2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg r) h_r (by norm_num)
    exact qPochR_pos r (r ^ 2) h_r h_r2
  have h_chi_q5 : 0 < chi (-q ^ 5) := by
    simp only [chi_neg]
    have h_q5 : 0 < q ^ 5 := pow_pos hq0 5
    have h_q5_lt1 : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    have h_q5_abs : |q ^ 5| < 1 := by rw [abs_of_pos h_q5]; exact h_q5_lt1
    have h_q5_10 : |(q ^ 5) ^ 2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg (q ^ 5)) h_q5_abs (by norm_num)
    exact qPochR_pos (q ^ 5) ((q ^ 5) ^ 2) h_q5_abs h_q5_10
  simp only [t2, r]
  apply div_pos (mul_pos hr0 h_chi_r) h_chi_q5

/-- Witness: rhs1(t₂(1/20)) < 1/2. -/
private theorem witness_rhs1_lt_half :
    rhs1 (t2 (1/20)) < 1/2 := by
  have ht : 0 < t2 (1/20 : ℝ) := t2_pos (1/20 : ℝ) (by norm_num) (by norm_num)
  have ht5 : t2 (1/20 : ℝ) < 1/5 := witness_t_small
  exact rhs1_lt_half_of_t_small _ ht ht5

/-- Witness: R(1/20) > 1/2. -/
private theorem witness_R_gt_half :
    (1:ℝ)/2 < R (1/20) := by
  have h0 : (0:ℝ) < 1/20 := by norm_num
  have h1 : (1:ℝ)/20 < 1 := by norm_num
  let r := (1/20:ℝ)^((1:ℝ)/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr5 : r^5 = 1/20 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
  have hrlo : (109:ℝ)/200 < r := by
    by_contra! hn
    have hh := pow_le_pow_left₀ hr0.le hn 5
    rw [hr5] at hh
    norm_num at hh
  have h := RRSmallBounds.R_lower (1/20:ℝ) h0 h1
  have hh : (1:ℝ)/2 < r / (1 + 1/20) := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1/20)).2
    linarith only [hrlo]
  exact hh.trans_le h

/-- Entry 2.6.1 (i) and (ii), verbatim, on the whole interval `0 < q < 1`. -/
def literalStatement : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → R q = rhs1 (t2 q) ∧ R (q ^ 2) = rhs2 (t2 q)

/-- The literal entry fails, e.g. at `q = 1/20`: numerically `R(q) = 0.52319`
while `rhs1(t₂(q)) = 0.26735`. -/
theorem not_literalStatement : ¬ literalStatement := by
  intro h
  have he := (h (1/20) (by norm_num) (by norm_num)).1
  have hl := witness_rhs1_lt_half
  have hr := witness_R_gt_half
  linarith

private theorem rhs1_eq_rad1 (t : ℝ) :
    rhs1 t=RNotes.PartI.Chapter02.T2Radicals.rad1 t := by
  have hX : T2Radicals.X t = (1 - t) *
      (1 + t * ((Real.sqrt 5 + 1) / 2))^2 -
      2 * t * (Real.sqrt 5 + 1) := by
    unfold T2Radicals.X T2Radicals.a
    ring
  have hY : T2Radicals.Y t = (1 - t) *
      (1 - t * ((Real.sqrt 5 - 1) / 2))^2 +
      2 * t * (Real.sqrt 5 - 1) := by
    unfold T2Radicals.Y T2Radicals.b
    ring
  unfold rhs1 T2Radicals.rad1 T2Radicals.x T2Radicals.y
  rw [hX, hY]
  unfold T2Radicals.j T2Radicals.k T2Radicals.a T2Radicals.b T2Radicals.c
  ring

private theorem rhs2_eq_rad2 (t : ℝ) :
    rhs2 t=RNotes.PartI.Chapter02.T2Radicals.rad2 t := by
  have hX : T2Radicals.X t = (1 - t) *
      (1 + t * ((Real.sqrt 5 + 1) / 2))^2 -
      2 * t * (Real.sqrt 5 + 1) := by
    unfold T2Radicals.X T2Radicals.a
    ring
  have hY : T2Radicals.Y t = (1 - t) *
      (1 - t * ((Real.sqrt 5 - 1) / 2))^2 +
      2 * t * (Real.sqrt 5 - 1) := by
    unfold T2Radicals.Y T2Radicals.b
    ring
  unfold rhs2 T2Radicals.rad2 T2Radicals.x T2Radicals.y
  rw [hX, hY]
  unfold T2Radicals.j2 T2Radicals.k2 T2Radicals.a T2Radicals.b T2Radicals.c
  ring

private theorem tCore_eq_t2 (q : ℝ) (h0 : 0<q) :
    RNotes.PartI.Chapter02.T2Analytic.tCore q=t2 q := by
  exact RNotes.PartI.Chapter02.T2Analytic.tCore_eq q h0

/-- Entry 2.6.1 (i) on its numerically determined exact range
`0 < q ≤ exp(-π√2)`. -/
theorem part01_of_le (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt 2)) :
    R q = rhs1 (t2 q) := by
  rw [rhs1_eq_rad1,← tCore_eq_t2 q hq0]
  exact (RNotes.PartI.Chapter02.T2Analytic.both_of_le q hq0 hq).1

/-- Entry 2.6.1 (ii) on its numerically determined exact range
`0 < q ≤ exp(-π√2)`. -/
theorem part02_of_le (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt 2)) :
    R (q ^ 2) = rhs2 (t2 q) := by
  rw [rhs2_eq_rad2,← tCore_eq_t2 q hq0]
  exact (RNotes.PartI.Chapter02.T2Analytic.both_of_le q hq0 hq).2

/-- Entry 2.6.1 (i) and (ii) for all sufficiently small `q > 0`. -/
theorem eventually :
    ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), R q = rhs1 (t2 q) ∧ R (q ^ 2) = rhs2 (t2 q) := by
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-Real.pi * Real.sqrt 2))] with q hq
  exact ⟨part01_of_le q hq.1 hq.2.le, part02_of_le q hq.1 hq.2.le⟩

end RNotes.PartI.Chapter02.Entry_2_6_1


