-- Prove2me | Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
-- name    : RNotes_PartII_Chapter01_Entry_1_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:28:38.283394+00:00
-- url     : https://prove2.me/theorems/8e3e0056-7621-5c14-b149-72e1ed0b5136
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_3_2
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 55 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_3_2 of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.3.2: a limiting case of q-Gauss

The source prints

`(-a*q;q)_∞ / (b*q;q)_∞ =
  ∑ n, (-b/a;q)_n * a^n * q^(n*(n+1)/2) /
    ((q;q)_n * (b*q;q)_n)`.

Its phrase “for any complex numbers `a` and `b`” needs two qualifications:
the displayed summand contains `b / a`, and its finite `(b*q;q)_n`
denominators may vanish.  We therefore distinguish the literal summand from
its polynomial continuation in `a`, and state denominator assumptions
explicitly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_3_2

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- No finite denominator `(b*q;q)_n` in the summand vanishes. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (b * q) q n ≠ 0

/-- The source's printed quantifier, together with the chapter convention. -/
def printedDomain (_a _b q : ℂ) : Prop :=
  chapterDomain q

/-- The domain on which the printed summand has its ordinary field meaning. -/
def literalDomain (a b q : ℂ) : Prop :=
  chapterDomain q ∧ a ≠ 0 ∧ DenominatorAdmissible b q

/-- The summand exactly as printed in Entry 1.3.2. -/
noncomputable def literalTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-b / a) q n *
      a ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/--
The polynomial numerator
`∏_{k<n} (a + b*q^k)` removes the apparent singularity at `a = 0`.
-/
noncomputable def scaledFinitePoch (a b q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (a + b * q ^ k)

/-- The termwise polynomial continuation of the printed summand at `a = 0`. -/
noncomputable def extendedTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  scaledFinitePoch a b q n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/-- The source series, represented through its polynomial continuation. -/
noncomputable def series (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedTerm a b q n

/-- The non-quadratic coefficient in the literal summand. -/
noncomputable def coefficient (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-b / a) q n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/-- The inverse of the two finite denominators in the extended summand. -/
noncomputable def denominatorCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch q q n *
    RNotes.Upstream.finiteQPoch (b * q) q n)⁻¹

/-- A polynomial form of the factor left after the q-Gauss parameter tends to zero. -/
noncomputable def deformation (q t : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, q * (q ^ k - t)

/-- The summand obtained before taking the auxiliary q-Gauss parameter to zero. -/
noncomputable def deformedTerm (a b q : ℂ) (N n : ℕ) : ℂ :=
  coefficient a b q n * a ^ n * deformation q (q ^ N) n

/-- The q-Gauss series before its auxiliary parameter tends to zero. -/
noncomputable def deformedSeries (a b q : ℂ) (N : ℕ) : ℂ :=
  ∑' n : ℕ, deformedTerm a b q N n

@[simp] theorem scaledFinitePoch_zero (a b q : ℂ) :
    scaledFinitePoch a b q 0 = 1 := by
  simp [scaledFinitePoch]

theorem scaledFinitePoch_succ (a b q : ℂ) (n : ℕ) :
    scaledFinitePoch a b q (n + 1) =
      scaledFinitePoch a b q n * (a + b * q ^ n) := by
  simp [scaledFinitePoch, Finset.prod_range_succ]

@[simp] theorem finiteQPoch_zero_parameter (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch 0 q n = 1 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, ih]
      simp

/--
Away from `a = 0`, the polynomial numerator is exactly
`(-b/a;q)_n * a^n`.
-/
theorem finitePoch_mul_pow_eq_scaledFinitePoch (a b q : ℂ)
    (ha : a ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-b / a) q n * a ^ n =
      scaledFinitePoch a b q n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, pow_succ,
        scaledFinitePoch_succ, ← ih]
      field_simp [ha]
      ring

/-- On the literal domain, the printed term equals its polynomial continuation. -/
theorem literalTerm_eq_extendedTerm (a b q : ℂ)
    (ha : a ≠ 0) (n : ℕ) :
    literalTerm a b q n = extendedTerm a b q n := by
  rw [literalTerm, extendedTerm,
    finitePoch_mul_pow_eq_scaledFinitePoch a b q ha n]

@[simp] theorem deformation_zero (q t : ℂ) :
    deformation q t 0 = 1 := by
  simp [deformation]

theorem deformation_succ (q t : ℂ) (n : ℕ) :
    deformation q t (n + 1) =
      deformation q t n * (q * (q ^ n - t)) := by
  simp [deformation, Finset.prod_range_succ]

/-- The deformation specializes to the triangular power at `t = 0`. -/
theorem deformation_at_zero (q : ℂ) (n : ℕ) :
    deformation q 0 n = q ^ RNotesQseries.triangular n := by
  induction n with
  | zero =>
      simp [deformation]
  | succ n ih =>
      rw [deformation_succ, ih, RNotesQseries.triangular_succ,
        pow_add, pow_succ]
      ring

/--
For nonzero `t`, the polynomial deformation is the finite factor appearing
after the q-Gauss substitution
`A=b*q`, `B=t`, `C=-a/b`.
-/
theorem finitePoch_inv_mul_pow_eq_deformation (q t : ℂ)
    (ht : t ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (1 / t) q n * (-q * t) ^ n =
      deformation q t n := by
  induction n with
  | zero =>
      simp [deformation]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, pow_succ,
        deformation_succ, ← ih]
      field_simp [ht]
      ring

/-- For each fixed index, the deformation tends to the triangular power. -/
theorem tendsto_deformation_qpow (q : ℂ) (hq : chapterDomain q)
    (n : ℕ) :
    Tendsto (fun N : ℕ => deformation q (q ^ N) n)
      atTop (𝓝 (q ^ RNotesQseries.triangular n)) := by
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have ht :
      Tendsto (fun t : ℂ => deformation q t n)
        (𝓝 0) (𝓝 (deformation q 0 n)) := by
    unfold deformation
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
  first | exact ht.comp hqpow | (have hsimpa_aux := ht.comp hqpow; simp [deformation_at_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht.comp hqpow; simp [deformation_at_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [deformation_at_zero] using ht.comp hqpow

/--
The finite-product coefficient in the literal summand is bounded on the
admissible domain.
-/
theorem exists_coefficient_norm_bound (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖coefficient a b q n‖ ≤ C := by
  have hbInfinity :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hb
  have hcoefficient :
      Tendsto (coefficient a b q) atTop
        (𝓝
          (qPochhammerInfinity (-b / a) q /
            (qPochhammerInfinity q q *
              qPochhammerInfinity (b * q) q))) := by
    exact
      (tendsto_finiteQPoch_atTop (-b / a) q hq).div
        ((tendsto_finiteQPoch_atTop q q hq).mul
          (tendsto_finiteQPoch_atTop (b * q) q hq))
        (mul_ne_zero (eulerPochhammerInfinity_ne_zero q hq) hbInfinity)
  obtain ⟨C, hC_pos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (coefficient a b q) hcoefficient).exists_pos_norm_le
  exact ⟨C, hC_pos, fun n => hC _ ⟨n, rfl⟩⟩

/--
Before its truncation index, the polynomial deformation is bounded by the
quadratic theta term with linear coefficient `2*q`.
-/
theorem norm_deformation_qpow_le (q : ℂ) (hq : chapterDomain q)
    (N n : ℕ) (hn : n ≤ N) :
    ‖deformation q (q ^ N) n‖ ≤ ‖thetaNatTerm (2 * q) q n‖ := by
  induction n with
  | zero =>
      simp [deformation, thetaNatTerm]
  | succ n ih =>
      have hnN : n ≤ N := le_trans (Nat.le_succ n) hn
      have hpow : ‖q‖ ^ N ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le hnN
      have hsub :
          ‖q ^ n - q ^ N‖ ≤ ‖q‖ ^ n + ‖q‖ ^ N := by
        simpa only [norm_pow] using norm_sub_le (q ^ n) (q ^ N)
      have hfactor :
          ‖q * (q ^ n - q ^ N)‖ ≤
            ‖(2 * q) * q ^ n‖ := by
        calc
          ‖q * (q ^ n - q ^ N)‖ =
              ‖q‖ * ‖q ^ n - q ^ N‖ := norm_mul _ _
          _ ≤
              ‖q‖ * (‖q‖ ^ n + ‖q‖ ^ N) :=
            mul_le_mul_of_nonneg_left hsub (norm_nonneg q)
          _ ≤ ‖q‖ * (‖q‖ ^ n + ‖q‖ ^ n) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right hpow _) (norm_nonneg q)
          _ = ‖(2 * q) * q ^ n‖ := by
            simp
            ring
      rw [deformation_succ, thetaNatTerm_succ, norm_mul, norm_mul]
      simpa [mul_comm] using
        mul_le_mul (ih hnN) hfactor (norm_nonneg _)
          (norm_nonneg _)

/-- Past the truncation index, the q-Gauss deformation vanishes. -/
theorem deformation_qpow_eq_zero (q : ℂ) (N n : ℕ) (hN : N < n) :
    deformation q (q ^ N) n = 0 := by
  rw [deformation]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hN)
  simp

/--
All deformed summands have one summable majorant, independently of the
q-Gauss truncation index.
-/
theorem norm_deformedTerm_le (a b q : ℂ)
    (hq : chapterDomain q) (C : ℝ)
    (hC : ∀ n : ℕ, ‖coefficient a b q n‖ ≤ C)
    (N n : ℕ) :
    ‖deformedTerm a b q N n‖ ≤
      C * ‖thetaNatTerm (2 * a * q) q n‖ := by
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg (coefficient a b q 0)).trans (hC 0)
  by_cases hn : n ≤ N
  · rw [deformedTerm, norm_mul, norm_mul]
    have hdeform := norm_deformation_qpow_le q hq N n hn
    have htheta :
        ‖a ^ n‖ * ‖thetaNatTerm (2 * q) q n‖ =
          ‖thetaNatTerm (2 * a * q) q n‖ := by
      simp only [thetaNatTerm, norm_mul, norm_pow]
      ring
    calc
      ‖coefficient a b q n‖ * ‖a ^ n‖ *
            ‖deformation q (q ^ N) n‖ ≤
          (C * ‖a ^ n‖) * ‖deformation q (q ^ N) n‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
          (norm_nonneg _)
      _ ≤ (C * ‖a ^ n‖) * ‖thetaNatTerm (2 * q) q n‖ :=
        mul_le_mul_of_nonneg_left hdeform
          (mul_nonneg hC_nonneg (norm_nonneg _))
      _ = C * ‖thetaNatTerm (2 * a * q) q n‖ := by
        calc
          C * ‖a ^ n‖ * ‖thetaNatTerm (2 * q) q n‖ =
              C * (‖a ^ n‖ * ‖thetaNatTerm (2 * q) q n‖) := by ring
          _ = C * ‖thetaNatTerm (2 * a * q) q n‖ := by rw [htheta]
  · have hzero := deformation_qpow_eq_zero q N n (Nat.lt_of_not_ge hn)
    simp [deformedTerm, hzero,
      mul_nonneg hC_nonneg (norm_nonneg (thetaNatTerm (2 * a * q) q n))]

/-- Each fixed deformed summand tends to the printed summand. -/
theorem tendsto_deformedTerm (a b q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => deformedTerm a b q N n)
      atTop (𝓝 (literalTerm a b q n)) := by
  have ht := tendsto_deformation_qpow q hq n
  have hc :
      Tendsto
        (fun _ : ℕ => coefficient a b q n * a ^ n)
        atTop (𝓝 (coefficient a b q n * a ^ n)) :=
    tendsto_const_nhds
  have hscaled := hc.mul ht
  have hliteral :
      literalTerm a b q n =
        (coefficient a b q n * a ^ n) *
          q ^ RNotesQseries.triangular n := by
    simp [coefficient, literalTerm, div_eq_mul_inv]
    ring
  rw [hliteral]
  simpa [deformedTerm] using hscaled

/--
Tannery's theorem passes the q-Gauss degeneration through the infinite sum.
The majorant is a quadratic theta tail, so no geometric restriction on `a`
is needed.
-/
theorem tendsto_deformedSeries (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    Tendsto (deformedSeries a b q) atTop
      (𝓝 (∑' n : ℕ, literalTerm a b q n)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_coefficient_norm_bound a b q hq hb
  have hbound :
      Summable (fun n : ℕ => C * ‖thetaNatTerm (2 * a * q) q n‖) :=
    (summable_thetaNatTerm (2 * a * q) q hq).norm.mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedTerm a b q N n‖ ≤
          C * ‖thetaNatTerm (2 * a * q) q n‖ :=
    Eventually.of_forall (norm_deformedTerm_le a b q hq C hC)
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedTerm a b q hq) hdominated
  first | exact ht | (have hsimpa_aux := ht; simp [deformedSeries] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [deformedSeries] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [deformedSeries] using ht

/-- On `a ≠ 0`, the literal and polynomially extended series agree. -/
theorem tsum_literalTerm_eq_series (a b q : ℂ) (ha : a ≠ 0) :
    (∑' n : ℕ, literalTerm a b q n) = series a b q := by
  apply tsum_congr
  exact literalTerm_eq_extendedTerm a b q ha

/--
The substituted q-Gauss summand is exactly the polynomial deformation used
above.
-/
theorem qGaussTerm_eq_deformedTerm (a b q : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0) (N n : ℕ) :
    QGauss.term (b * q) (q ^ N) (-a / b) q n =
      deformedTerm a b q N n := by
  have ht : q ^ N ≠ 0 := pow_ne_zero N hq0
  have hinv :
      1 / (-a / b) = -b / a := by
    field_simp [ha, hb]
  have hparameter :
      b * q * q ^ N * (-a / b) = a * (-q * q ^ N) := by
    field_simp [hb]
  have hdeformation :=
    finitePoch_inv_mul_pow_eq_deformation q (q ^ N) ht n
  rw [QGauss.term, deformedTerm, coefficient, hinv, hparameter, mul_pow,
    ← hdeformation]
  simp only [div_eq_mul_inv]
  ring

/-- The substituted q-Gauss series is the deformed series. -/
theorem qGaussSeries_eq_deformedSeries (a b q : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    QGauss.series (b * q) (q ^ N) (-a / b) q =
      deformedSeries a b q N := by
  apply tsum_congr
  exact qGaussTerm_eq_deformedTerm a b q ha hb hq0 N

/--
For all sufficiently large truncation indices, the substituted parameters
satisfy the q-Gauss source domain.
-/
theorem eventually_qGauss_sourceDomain (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      QGauss.sourceDomain (b * q) (q ^ N) (-a / b) q := by
  have htozero :
      Tendsto (fun N : ℕ => -a * q * q ^ N) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq) :
        Tendsto (fun N : ℕ => (-a * q) * q ^ N)
          atTop (𝓝 ((-a * q) * 0)))
  have hsmall :
      ∀ᶠ N : ℕ in atTop, ‖-a * q * q ^ N‖ < 1 :=
    (tendsto_norm.comp htozero).eventually
      (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  filter_upwards [hsmall] with N hN
  refine ⟨hq, ?_, ?_⟩
  · have hparameter :
        b * q * q ^ N * (-a / b) = -a * q * q ^ N := by
      field_simp [hb]
    simpa [hparameter] using hN
  · exact mul_ne_zero (pow_ne_zero N hq0) (div_ne_zero (neg_ne_zero.mpr ha) hb)

/--
On the nonzero-parameter sublocus, Entry 1.3.2 follows by the limiting
substitution in q-Gauss used by the source.
-/
theorem crossMultiplied_of_ne_zero (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0) (hb0 : b ≠ 0)
    (hq0 : q ≠ 0) (hb : DenominatorAdmissible b q) :
    qPochhammerInfinity (-a * q) q =
      qPochhammerInfinity (b * q) q * series a b q := by
  have hsource :=
    eventually_qGauss_sourceDomain a b q hq ha hb0 hq0
  have hequality :
      ∀ᶠ N : ℕ in atTop,
        qPochhammerInfinity (-a * q) q *
            qPochhammerInfinity (b * q ^ (N + 1)) q =
          qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (-a * q ^ (N + 1)) q *
              deformedSeries a b q N := by
    filter_upwards [hsource] with N hsourceN
    have hcross :=
      QGauss.crossMultiplied (b * q) (q ^ N) (-a / b) q hsourceN hb
    rw [QGauss.crossMultipliedStatement,
      qGaussSeries_eq_deformedSeries a b q ha hb0 hq0 N] at hcross
    have hac : b * q * (-a / b) = -a * q := by
      field_simp [hb0]
    have hab : b * q * q ^ N = b * q ^ (N + 1) := by
      rw [pow_succ']
      ring
    have habc :
        b * q * q ^ N * (-a / b) = -a * q ^ (N + 1) := by
      field_simp [hb0]
      rw [pow_succ']
    have habc' :
        b * (q ^ (N + 1) * (-a / b)) = -a * q ^ (N + 1) := by
      field_simp [hb0]
    simpa [hac, hab, habc, habc', mul_assoc] using hcross
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (-a * q) q *
            qPochhammerInfinity (b * q ^ (N + 1)) q)
        atTop (𝓝 (qPochhammerInfinity (-a * q) q)) := by
    have ht :=
      tendsto_qPochhammerInfinity_parameter_qpow (b * q) q hq
    have hrewrite (N : ℕ) :
        b * q ^ (N + 1) = (b * q) * q ^ N := by
      rw [pow_succ']
      ring
    simpa [hrewrite] using tendsto_const_nhds.mul ht
  have hseries :
      Tendsto (deformedSeries a b q) atTop (𝓝 (series a b q)) := by
    simpa [tsum_literalTerm_eq_series a b q ha] using
      tendsto_deformedSeries a b q hq hb
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (-a * q ^ (N + 1)) q *
              deformedSeries a b q N)
        atTop
        (𝓝 (qPochhammerInfinity (b * q) q * series a b q)) := by
    have ht :=
      tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq
    have hrewrite (N : ℕ) :
        -a * q ^ (N + 1) = (-a * q) * q ^ N := by
      rw [pow_succ']
      ring
    simpa [hrewrite, mul_assoc] using
      (tendsto_const_nhds.mul ht).mul hseries
  exact tendsto_nhds_unique (hleft.congr' hequality) hright

/-! ## Boundary parameters -/

/-- At zero base, every positive-index extended summand vanishes. -/
theorem extendedTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    extendedTerm a b 0 (n + 1) = 0 := by
  rw [extendedTerm, RNotesQseries.triangular_succ, pow_add]
  simp

/-- The extended series has value one at zero base. -/
@[simp] theorem series_q_zero (a b : ℂ) :
    series a b 0 = 1 := by
  rw [series, tsum_eq_single 0]
  · simp [extendedTerm, scaledFinitePoch]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedTerm_q_zero_succ a b n

/--
If `‖b‖ ≤ 1`, each polynomial numerator is bounded by
`(‖a‖ + 1)^n`.
-/
theorem norm_scaledFinitePoch_le (a b q : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖scaledFinitePoch a b q n‖ ≤ (‖a‖ + 1) ^ n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      have hqpow : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖a + b * q ^ n‖ ≤ ‖a‖ + 1 := by
        calc
          ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b * q ^ n‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ ‖a‖ + 1 := by
            gcongr
            calc
              ‖b‖ * ‖q‖ ^ n ≤ 1 * 1 :=
                mul_le_mul hb hqpow (pow_nonneg (norm_nonneg q) n)
                  zero_le_one
              _ = 1 := by ring
      rw [scaledFinitePoch_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pow_nonneg (by positivity) n)

/-- For fixed length, the polynomial numerator is continuous along `b=q^N`. -/
theorem tendsto_scaledFinitePoch_b_qpow (a q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => scaledFinitePoch a (q ^ N) q n)
      atTop (𝓝 (scaledFinitePoch a 0 q n)) := by
  unfold scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simpa using tendsto_const_nhds.add (hqpow.mul_const (q ^ k))

/--
The extended series is continuous when `b=q^N` tends to zero.  Uniform
control of both denominator families and a quadratic theta majorant justify
the passage through the sum.
-/
theorem tendsto_series_b_qpow (a q : ℂ) (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => series a (q ^ N) q)
      atTop (𝓝 (series a 0 q)) := by
  have heuler : QGauss.DenominatorAdmissible q q :=
    fun n => finiteEulerPochhammer_ne_zero q hq n
  obtain ⟨D, hD_nonneg, hD⟩ :=
    QGauss.exists_shiftedDenominator_inv_norm_bound q q hq heuler
  let c : ℂ := ((‖a‖ + 1 : ℝ) : ℂ) * q
  have hbound :
      Summable (fun n : ℕ => (D * D) * ‖thetaNatTerm c q n‖) :=
    (summable_thetaNatTerm c q hq).norm.mul_left (D * D)
  have hc_norm : ‖c‖ = (‖a‖ + 1) * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ + 1)]
  have htheta (n : ℕ) :
      (‖a‖ + 1) ^ n * ‖q ^ RNotesQseries.triangular n‖ =
        ‖thetaNatTerm c q n‖ := by
    simp only [thetaNatTerm, norm_mul, norm_pow, hc_norm,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    rw [mul_pow]
    ring
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖extendedTerm a (q ^ N) q n‖ ≤
          (D * D) * ‖thetaNatTerm c q n‖ := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hscaled :=
        norm_scaledFinitePoch_le a (q ^ N) q hq hqN n
      have hfirst : ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ D := by
        simpa using hD 0 n
      have hsecond :
          ‖(RNotes.Upstream.finiteQPoch (q ^ N * q) q n)⁻¹‖ ≤ D := by
        simpa [mul_comm] using hD N n
      rw [extendedTerm, div_eq_mul_inv, mul_inv_rev,
        norm_mul, norm_mul, norm_mul]
      calc
        ‖scaledFinitePoch a (q ^ N) q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              (‖(RNotes.Upstream.finiteQPoch (q ^ N * q) q n)⁻¹‖ *
                ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) ≤
            ((‖a‖ + 1) ^ n *
              ‖q ^ RNotesQseries.triangular n‖) * (D * D) := by
          gcongr
        _ = (D * D) * ‖thetaNatTerm c q n‖ := by
          rw [htheta]
          ring
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => extendedTerm a (q ^ N) q n)
        atTop (𝓝 (extendedTerm a 0 q n)) := by
    have hscaled := tendsto_scaledFinitePoch_b_qpow a q hq n
    have hden :=
      tendsto_finiteQPoch_parameter_qpow q q hq n
    have hconst :
        Tendsto
          (fun _ : ℕ =>
            q ^ RNotesQseries.triangular n /
              RNotes.Upstream.finiteQPoch q q n)
          atTop
          (𝓝
            (q ^ RNotesQseries.triangular n /
              RNotes.Upstream.finiteQPoch q q n)) :=
      tendsto_const_nhds
    have ht := (hscaled.mul hconst).div hden one_ne_zero
    have hterm (N : ℕ) :
        scaledFinitePoch a (q ^ N) q n *
              (q ^ RNotesQseries.triangular n /
                RNotes.Upstream.finiteQPoch q q n) /
              RNotes.Upstream.finiteQPoch (q * q ^ N) q n =
            extendedTerm a (q ^ N) q n := by
      simp [extendedTerm, div_eq_mul_inv, mul_comm, mul_assoc]
    have ht' :
        Tendsto (fun N : ℕ => extendedTerm a (q ^ N) q n)
          atTop
          (𝓝
            (scaledFinitePoch a 0 q n *
              (q ^ RNotesQseries.triangular n /
                RNotes.Upstream.finiteQPoch q q n) / 1)) :=
      ht.congr' (Eventually.of_forall hterm)
    have hlimit :
        scaledFinitePoch a 0 q n *
              (q ^ RNotesQseries.triangular n /
                RNotes.Upstream.finiteQPoch q q n) / 1 =
            extendedTerm a 0 q n := by
      simp [extendedTerm, div_eq_mul_inv, mul_comm, mul_assoc]
    rw [hlimit] at ht'
    exact ht'
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [series] using ht

/-- The shifted Euler denominators used to approach `b=0` are admissible. -/
theorem denominatorAdmissible_qpow (q : ℂ) (hq : chapterDomain q)
    (N : ℕ) :
    DenominatorAdmissible (q ^ N) q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖q‖ ^ (N + 1 + k) = 1 := by
    rw [← norm_pow]
    have hpower :
        q ^ (N + 1 + k) = q ^ N * q * q ^ k := by
      rw [pow_add, pow_add]
      ring
    rw [hpower, ← hfactor]
    simp
  have hlt : ‖q‖ ^ (N + 1 + k) < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact (ne_of_lt hlt) hnorm

/--
The denominator-cleared identity also holds at `b=0`, by continuity from the
admissible sequence `b=q^N`.
-/
theorem crossMultiplied_b_zero (a q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-a * q) q =
      qPochhammerInfinity (0 * q) q * series a 0 q := by
  have hequality (N : ℕ) :
      qPochhammerInfinity (-a * q) q =
        qPochhammerInfinity (q ^ N * q) q * series a (q ^ N) q :=
    crossMultiplied_of_ne_zero a (q ^ N) q hq ha
      (pow_ne_zero N hq0) hq0 (denominatorAdmissible_qpow q hq N)
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (q ^ N * q) q * series a (q ^ N) q)
        atTop (𝓝 (series a 0 q)) := by
    have hp :=
      tendsto_qPochhammerInfinity_parameter_qpow q q hq
    simpa [mul_comm] using hp.mul (tendsto_series_b_qpow a q hq)
  have hleft :
      Tendsto (fun _ : ℕ => qPochhammerInfinity (-a * q) q)
        atTop (𝓝 (qPochhammerInfinity (-a * q) q)) :=
    tendsto_const_nhds
  have hvalue :=
    tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hequality)) hright
  simpa [qPochhammerInfinity, qPochhammerFactor] using hvalue

/-- Denominator-cleared statement of Entry 1.3.2. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (-a * q) q =
    qPochhammerInfinity (b * q) q * series a b q

/--
The denominator-cleared identity holds wherever the literal source summand
is defined: `a ≠ 0`, `‖q‖ < 1`, and all finite `(b*q;q)_n`
denominators are nonzero.
-/
theorem crossMultiplied (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0)
    (hb : DenominatorAdmissible b q) :
    crossMultipliedStatement a b q := by
  rw [crossMultipliedStatement]
  by_cases hq0 : q = 0
  · subst q
    simp [series_q_zero, qPochhammerInfinity, qPochhammerFactor]
  by_cases hb0 : b = 0
  · subst b
    exact crossMultiplied_b_zero a q hq ha hq0
  · exact crossMultiplied_of_ne_zero a b q hq ha hb0 hq0 hb

/--
On the admissible domain, the inverse product of the two finite denominators
is uniformly bounded.
-/
theorem exists_denominatorCoefficient_norm_bound (b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖denominatorCoefficient b q n‖ ≤ C := by
  have hbInfinity :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hb
  have hdenominator :
      Tendsto (denominatorCoefficient b q) atTop
        (𝓝
          (qPochhammerInfinity q q *
            qPochhammerInfinity (b * q) q)⁻¹) := by
    apply
      ((tendsto_finiteQPoch_atTop q q hq).mul
        (tendsto_finiteQPoch_atTop (b * q) q hq)).inv₀
    exact mul_ne_zero (eulerPochhammerInfinity_ne_zero q hq) hbInfinity
  obtain ⟨C, hC_pos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (denominatorCoefficient b q) hdenominator).exists_pos_norm_le
  exact ⟨C, hC_pos, fun n => hC _ ⟨n, rfl⟩⟩

/-- The polynomial numerator has the elementary exponential bound
`(‖a‖ + ‖b‖)^n`. -/
theorem norm_scaledFinitePoch_le_general (a b q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖scaledFinitePoch a b q n‖ ≤ (‖a‖ + ‖b‖) ^ n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      have hqpow : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b‖ := by
        calc
          ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b * q ^ n‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ ‖a‖ + ‖b‖ :=
            add_le_add_right
              (mul_le_of_le_one_right (norm_nonneg b) hqpow) _
      rw [scaledFinitePoch_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pow_nonneg (by positivity) n)

/--
The polynomially extended summand is absolutely summable throughout the
chapter domain once its finite denominators are admissible.
-/
theorem extendedTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    Summable (extendedTerm a b q) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_denominatorCoefficient_norm_bound b q hq hb
  let c : ℂ := ((‖a‖ + ‖b‖ : ℝ) : ℂ) * q
  have hc_norm : ‖c‖ = (‖a‖ + ‖b‖) * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  have htheta (n : ℕ) :
      (‖a‖ + ‖b‖) ^ n *
          ‖q ^ RNotesQseries.triangular n‖ =
        ‖thetaNatTerm c q n‖ := by
    simp only [thetaNatTerm, norm_mul, norm_pow, hc_norm,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    rw [mul_pow]
    ring
  have hbound :
      Summable (fun n : ℕ => C * ‖thetaNatTerm c q n‖) :=
    (summable_thetaNatTerm c q hq).norm.mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  have hscaled := norm_scaledFinitePoch_le_general a b q hq n
  rw [extendedTerm, div_eq_mul_inv, norm_mul, norm_mul]
  change
    ‖scaledFinitePoch a b q n‖ *
          ‖q ^ RNotesQseries.triangular n‖ *
          ‖denominatorCoefficient b q n‖ ≤
      C * ‖thetaNatTerm c q n‖
  calc
    ‖scaledFinitePoch a b q n‖ *
          ‖q ^ RNotesQseries.triangular n‖ *
          ‖denominatorCoefficient b q n‖ ≤
        ((‖a‖ + ‖b‖) ^ n *
          ‖q ^ RNotesQseries.triangular n‖) * C := by
      gcongr
      exact hC n
    _ = C * ‖thetaNatTerm c q n‖ := by
      rw [htheta]
      ring

/-- The source's literal summand is absolutely summable on its literal domain. -/
theorem literalTerm_summable (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0)
    (hb : DenominatorAdmissible b q) :
    Summable (literalTerm a b q) := by
  apply (extendedTerm_summable a b q hq hb).congr
  intro n
  exact (literalTerm_eq_extendedTerm a b q ha n).symm

/--
When `‖a‖ ≤ 1`, the polynomial numerator is bounded by
`(1 + ‖b‖)^n`.
-/
theorem norm_scaledFinitePoch_le_of_norm_a_le_one (a b q : ℂ)
    (hq : chapterDomain q) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖scaledFinitePoch a b q n‖ ≤ (1 + ‖b‖) ^ n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      have hqpow : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖a + b * q ^ n‖ ≤ 1 + ‖b‖ := by
        calc
          ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b * q ^ n‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ 1 + ‖b‖ := by
            gcongr
            exact mul_le_of_le_one_right (norm_nonneg b) hqpow
      rw [scaledFinitePoch_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pow_nonneg (by positivity) n)

/-- For fixed length, the polynomial numerator is continuous along `a=q^N`. -/
theorem tendsto_scaledFinitePoch_a_qpow (b q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => scaledFinitePoch (q ^ N) b q n)
      atTop (𝓝 (scaledFinitePoch 0 b q n)) := by
  unfold scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simpa using hqpow.add_const (b * q ^ k)

/--
The polynomially extended series is continuous when `a=q^N` tends to zero.
-/
theorem tendsto_series_a_qpow (b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    Tendsto (fun N : ℕ => series (q ^ N) b q)
      atTop (𝓝 (series 0 b q)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_denominatorCoefficient_norm_bound b q hq hb
  let c : ℂ := ((1 + ‖b‖ : ℝ) : ℂ) * q
  have hbound :
      Summable (fun n : ℕ => C * ‖thetaNatTerm c q n‖) :=
    (summable_thetaNatTerm c q hq).norm.mul_left C
  have hc_norm : ‖c‖ = (1 + ‖b‖) * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖b‖)]
  have htheta (n : ℕ) :
      (1 + ‖b‖) ^ n * ‖q ^ RNotesQseries.triangular n‖ =
        ‖thetaNatTerm c q n‖ := by
    simp only [thetaNatTerm, norm_mul, norm_pow, hc_norm,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    rw [mul_pow]
    ring
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖extendedTerm (q ^ N) b q n‖ ≤
          C * ‖thetaNatTerm c q n‖ := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hscaled :=
        norm_scaledFinitePoch_le_of_norm_a_le_one
          (q ^ N) b q hq hqN n
      rw [extendedTerm, div_eq_mul_inv, norm_mul, norm_mul]
      change
        ‖scaledFinitePoch (q ^ N) b q n‖ *
            ‖q ^ RNotesQseries.triangular n‖ *
              ‖denominatorCoefficient b q n‖ ≤
          C * ‖thetaNatTerm c q n‖
      calc
        ‖scaledFinitePoch (q ^ N) b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              ‖denominatorCoefficient b q n‖ ≤
            ((1 + ‖b‖) ^ n *
              ‖q ^ RNotesQseries.triangular n‖) * C := by
          gcongr
          exact hC n
        _ = C * ‖thetaNatTerm c q n‖ := by
          rw [htheta]
          ring
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => extendedTerm (q ^ N) b q n)
        atTop (𝓝 (extendedTerm 0 b q n)) := by
    have hscaled := tendsto_scaledFinitePoch_a_qpow b q hq n
    have hconstant :
        Tendsto
          (fun _ : ℕ =>
            q ^ RNotesQseries.triangular n /
              (RNotes.Upstream.finiteQPoch q q n *
                RNotes.Upstream.finiteQPoch (b * q) q n))
          atTop
          (𝓝
            (q ^ RNotesQseries.triangular n /
              (RNotes.Upstream.finiteQPoch q q n *
                RNotes.Upstream.finiteQPoch (b * q) q n))) :=
      tendsto_const_nhds
    have ht := hscaled.mul hconstant
    have hlimit :
        extendedTerm 0 b q n =
          scaledFinitePoch 0 b q n *
            (q ^ RNotesQseries.triangular n /
              (RNotes.Upstream.finiteQPoch q q n *
                RNotes.Upstream.finiteQPoch (b * q) q n)) := by
      unfold extendedTerm
      ring
    rw [hlimit]
    apply ht.congr'
    filter_upwards with N
    unfold extendedTerm
    ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [series] using ht

/--
The polynomial continuation supplies the removable value at the source's
undefined parameter `a=0`.
-/
theorem removableExtension (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    crossMultipliedStatement a b q := by
  by_cases ha : a = 0
  · subst a
    rw [crossMultipliedStatement]
    by_cases hq0 : q = 0
    · subst q
      simp [series_q_zero, qPochhammerInfinity, qPochhammerFactor]
    · have hequality (N : ℕ) :
          qPochhammerInfinity (-(q ^ N) * q) q =
            qPochhammerInfinity (b * q) q * series (q ^ N) b q := by
          simpa [crossMultipliedStatement, neg_mul] using
            crossMultiplied (q ^ N) b q hq
            (pow_ne_zero N hq0) hb
      have hleft :
          Tendsto
            (fun N : ℕ => qPochhammerInfinity (-(q ^ N) * q) q)
            atTop (𝓝 1) := by
        have hp :=
          tendsto_qPochhammerInfinity_parameter_qpow (-q) q hq
        have hrewrite (N : ℕ) :
            -(q ^ N) * q = (-q) * q ^ N := by ring
        simpa [hrewrite] using hp
      have hright :
          Tendsto
            (fun N : ℕ =>
              qPochhammerInfinity (b * q) q * series (q ^ N) b q)
            atTop
            (𝓝 (qPochhammerInfinity (b * q) q * series 0 b q)) :=
        tendsto_const_nhds.mul (tendsto_series_a_qpow b q hq hb)
      have hvalue :=
        tendsto_nhds_unique
          (hleft.congr' (Eventually.of_forall hequality)) hright
      simpa [qPochhammerInfinity, qPochhammerFactor] using hvalue
  · exact crossMultiplied a b q hq ha hb

/-- Quotient statement on the locus where the displayed product denominator is nonzero. -/
noncomputable def regularLocusStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (b * q) q ≠ 0 ∧
    (∑' n : ℕ, literalTerm a b q n) =
      qPochhammerInfinity (-a * q) q /
        qPochhammerInfinity (b * q) q

/--
On the literal source domain, finite denominator admissibility also makes
the analytic product denominator nonzero, so the quotient printed by the
source follows from the denominator-cleared identity.
-/
theorem regularLocus (a b q : ℂ)
    (hdomain : literalDomain a b q) :
    regularLocusStatement a b q := by
  rcases hdomain with ⟨hq, ha, hb⟩
  have hbInfinity :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hb
  refine ⟨hbInfinity, ?_⟩
  rw [tsum_literalTerm_eq_series a b q ha]
  apply (eq_div_iff hbInfinity).mpr
  have hcross := crossMultiplied a b q hq ha hb
  rw [crossMultipliedStatement] at hcross
  simpa [mul_comm] using hcross.symm

/--
The printed phrase “for any complex numbers `a` and `b`” includes `a=0`,
where the displayed factor `-b/a` has no ordinary field meaning.
-/
theorem printedDomain_allows_undefined_a :
    ∃ a b q : ℂ, printedDomain a b q ∧ ¬literalDomain a b q := by
  refine ⟨0, 0, 0, ?_, ?_⟩
  · norm_num [printedDomain, chapterDomain]
  · simp [literalDomain]

/--
The same printed quantifier also permits zeros in `(b*q;q)_n`; this is
independent of the removable singularity at `a=0`.
-/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a b q : ℂ,
      printedDomain a b q ∧ a ≠ 0 ∧ ¬DenominatorAdmissible b q := by
  refine ⟨1, 2, 1 / 2, ?_, by norm_num, ?_⟩
  · norm_num [printedDomain, chapterDomain]
  · intro h
    have hzero := h 1
    norm_num [RNotes.Upstream.finiteQPoch] at hzero

end RNotes.PartII.Chapter01.Entry_1_3_2


