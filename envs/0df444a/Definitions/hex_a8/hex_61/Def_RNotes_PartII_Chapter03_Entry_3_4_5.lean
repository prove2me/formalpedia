-- Prove2me | Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5
-- name    : RNotes_PartII_Chapter03_Entry_3_4_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:20:11.06607+00:00
-- url     : https://prove2.me/theorems/a86160d1-2624-5fd9-a4cd-12743ee1d8bc
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_5
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 85 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_5 of the rnote repository at 10f18208.

import Definitions.hex_d2.hex_15.Def_RNotes_PartII_Chapter03_Entry_3_4_3
import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.4.5

Entry 3.4.5 (p. 14):
```text
  ∑_{n ≥ 0} (-q; q²)_n / (q; q)_{2n+1} q^n = ψ(-q³) / φ(-q)
```

The source proof applies (1.2.10) with `q → q²` and then Entry 3.4.1 at
`a = q`.  We derive the required Euler transformation from standard Heine,
remove its singular auxiliary parameter by dominated convergence, and evaluate
the removable diagonal of Entry 3.4.1 through regular annular parameters.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_5

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide disk on which the printed series and products converge. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand in Entry 3.4.5. -/
noncomputable def term (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n /
    Upstream.finiteQPoch q q (2 * n + 1) * q ^ n

/-- The series on the left of (3.4.8). -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, term q n

/-- The transformed summand in equation (3.4.9). -/
noncomputable def transformedTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n /
    Upstream.finiteQPoch q q (2 * n + 1) * q ^ (n ^ 2 + n)

/-- The transformed series in equation (3.4.9). -/
noncomputable def transformedSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, transformedTerm q n

/-- Ramanujan's `ψ(-q³)` using the bilateral theta definition. -/
noncomputable def psiNeg3 (q : ℂ) : ℂ :=
  Chapter01.Entry_1_6_6.psi (-q ^ 3)

/-- Entry 3.4.5 in the source's notation. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = psiNeg3 q / Chapter01.Entry_1_4_9.phiNeg q

/-! ## Specialization of Entry 3.4.1 at `a=q` -/

/-- Removing the first factor from `(q;q)_{2n+1}` leaves
`(q²;q)_{2n}`. -/
theorem finiteDenominator_shift (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n + 1) =
      (1 - q) * Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
  have hsplit := finiteQPoch_add q q 1 (2 * n)
  simpa [Upstream.finiteQPoch, pow_two, Nat.add_comm] using hsplit

/-- The first series in Entry 3.4.1 becomes `(1-q)` times the transformed
series in (3.4.9). -/
theorem firstTerm_specialization (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Entry_3_4_1.firstTerm q q n =
      (1 - q) * transformedTerm q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 2) q hq2 hq (2 * n)
  have hone : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hq1 : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  rw [Entry_3_4_1.firstTerm, transformedTerm,
    show -q * q = -q ^ 2 by ring,
    show q * q = q ^ 2 by ring,
    finiteDenominator_shift]
  field_simp [hden, hone]
  rw [pow_add]
  ring

/-- At `a=q≠0`, the numerator of every second-series term contains the
zero factor `1-q⁻¹q`. -/
theorem secondTerm_specialization (q : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    Entry_3_4_1.secondTerm q q m = 0 := by
  have hzero : Upstream.finiteQPoch (1 / q) q (2 * (m + 1)) = 0 := by
    rw [finiteQPoch_eq_prod_range]
    apply Finset.prod_eq_zero (i := 1)
    · simp
      omega
    · simp [hq0]
  rw [Entry_3_4_1.secondTerm, hzero]
  ring

theorem firstSeries_specialization (q : ℂ) (hq : chapterDomain q) :
    Entry_3_4_1.firstSeries q q = (1 - q) * transformedSeries q := by
  rw [Entry_3_4_1.firstSeries, transformedSeries, ← tsum_mul_left]
  exact tsum_congr (firstTerm_specialization q hq)

theorem secondSeries_specialization (q : ℂ) (hq0 : q ≠ 0) :
    Entry_3_4_1.secondSeries q q = 0 := by
  have hzero : (fun m : ℕ => Entry_3_4_1.secondTerm q q m) =
      (fun _ : ℕ => (0 : ℂ)) := by
    funext m
    exact secondTerm_specialization q hq0 m
  rw [Entry_3_4_1.secondSeries, hzero, tsum_zero]

/-! ## The removable diagonal value of Entry 3.4.1 -/

/-- A regular parameter in the annulus `|q|<|a|<1` approaching the
diagonal value `a=q`. -/
noncomputable def diagonalParameter (q : ℂ) (N : ℕ) : ℂ :=
  q / Entry_3_4_1.specialParameter q N

/-- The regular diagonal parameters converge to `q`. -/
theorem tendsto_diagonalParameter (q : ℂ) :
    Tendsto (diagonalParameter q) atTop (nhds q) := by
  have hs := Entry_3_4_1.tendsto_specialParameter q
  first | exact (tendsto_const_nhds.div hs (by norm_num : (1 : ℂ) ≠ 0))
        | (have hsimpa_aux := (tendsto_const_nhds.div hs (by norm_num : (1 : ℂ) ≠ 0)); simp [diagonalParameter] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (tendsto_const_nhds.div hs (by norm_num : (1 : ℂ) ≠ 0)); simp [diagonalParameter] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta diagonalParameter; simpa [diagonalParameter] using (tendsto_const_nhds.div hs (by norm_num : (1 : ℂ) ≠ 0)))
        | (convert (tendsto_const_nhds.div hs (by norm_num : (1 : ℂ) ≠ 0)) using 2 <;> first | rfl | (funext n; simp [diagonalParameter]) | simp [diagonalParameter])
        | simpa [diagonalParameter] using (tendsto_const_nhds.div hs (by norm_num : (1 : ℂ) ≠ 0))

/-- Each diagonal parameter lies strictly outside the circle of radius
`|q|`. -/
theorem norm_q_lt_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    ‖q‖ < ‖diagonalParameter q N‖ := by
  have hspos : 0 < ‖Entry_3_4_1.specialParameter q N‖ :=
    (norm_nonneg q).trans_lt
      (Entry_3_4_1.norm_lt_specialParameter hq N)
  have hslt := Entry_3_4_1.specialParameter_norm_lt_one hq N
  rw [diagonalParameter, norm_div]
  rw [lt_div_iff₀ hspos]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hq0) hslt

/-- Each diagonal parameter remains in the open unit disk. -/
theorem diagonalParameter_norm_lt_one
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    ‖diagonalParameter q N‖ < 1 := by
  have hspos : 0 < ‖Entry_3_4_1.specialParameter q N‖ :=
    (norm_nonneg q).trans_lt
      (Entry_3_4_1.norm_lt_specialParameter hq N)
  rw [diagonalParameter, norm_div, div_lt_one hspos]
  exact Entry_3_4_1.norm_lt_specialParameter hq N

/-- Entry 3.4.1 applies at every regular diagonal parameter. -/
theorem entry341_statement_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    Entry_3_4_1.statement (diagonalParameter q N) q := by
  have hqa := norm_q_lt_diagonalParameter hq hq0 N
  have ha := diagonalParameter_norm_lt_one hq N
  have hsource : Entry_3_4_1.sourceDomain (diagonalParameter q N) q :=
    ⟨hq, norm_ne_zero_iff.mp
      (ne_of_gt ((norm_nonneg q).trans_lt hqa))⟩
  exact Entry_3_4_1.statement_of_finiteWatson_all hsource hq0
    (Entry_3_4_1.denominatorAdmissible_of_norm_between hq0 hqa ha)
    (Entry_3_4_1.baileyProductAdmissible_of_norm_between hqa ha)

/-- Fixed first-series summands converge at the diagonal endpoint. -/
theorem tendsto_entry341_firstTerm_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.firstTerm (diagonalParameter q N) q n)
      atTop (nhds (Entry_3_4_1.firstTerm q q n)) := by
  have ha := tendsto_diagonalParameter q
  have hnum := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) (ha.neg.mul_const q) n
  have hdenParameter : Tendsto
      (fun N : ℕ => diagonalParameter q N * q)
      atTop (nhds (q * q)) :=
    ha.mul_const q
  have hden := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q) hdenParameter (2 * n)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden0 : Upstream.finiteQPoch (q * q) q (2 * n) ≠ 0 :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q * q) q (by simpa [pow_two] using hq2) hq (2 * n)
  simpa [Entry_3_4_1.firstTerm] using
    ((hnum.div hden hden0).mul (ha.pow n)).mul_const (q ^ (n ^ 2))

/-- The endpoint denominator `(-1;q²)_n` never vanishes. -/
theorem finiteQPoch_neg_one_ne_zero
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Upstream.finiteQPoch (-1) (q ^ 2) n ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hshift := qPochhammerInfinity_one_step (-1 : ℂ) (q ^ 2) hq2
  have hinf : qPochhammerInfinity (-1) (q ^ 2) ≠ 0 := by
    rw [hshift]
    exact mul_ne_zero (by norm_num) (by
      simpa only [neg_one_mul] using
        qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-1 : ℂ) (q ^ 2) hq2 n
  intro hzero
  apply hinf
  rw [hsplit, hzero, zero_mul]

/-- Fixed second-series summands converge to their zero diagonal value. -/
theorem tendsto_entry341_secondTerm_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (m : ℕ) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.secondTerm
        (diagonalParameter q N) q m)
      atTop (nhds (Entry_3_4_1.secondTerm q q m)) := by
  have ha := tendsto_diagonalParameter q
  have hinv := ha.inv₀ hq0
  have hnumParameter : Tendsto
      (fun N : ℕ => 1 / diagonalParameter q N)
      atTop (nhds (1 / q)) := by
    simpa [div_eq_mul_inv] using hinv
  have hdenParameter : Tendsto
      (fun N : ℕ => -q / diagonalParameter q N)
      atTop (nhds (-q / q)) := by
    simpa [div_eq_mul_inv] using hinv.const_mul (-q)
  have hnum := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q) hnumParameter (2 * (m + 1))
  have hden := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) hdenParameter (m + 1)
  have hden0 : Upstream.finiteQPoch (-q / q) (q ^ 2) (m + 1) ≠ 0 := by
    simpa [hq0] using finiteQPoch_neg_one_ne_zero hq (m + 1)
  simpa [Entry_3_4_1.secondTerm] using
    (hnum.div hden hden0).mul_const (q ^ (m + 1))

/-- Tannery's theorem passes the diagonal limit through the first source
series. -/
theorem tendsto_entry341_firstSeries_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.firstSeries (diagonalParameter q N) q)
      atTop (nhds (Entry_3_4_1.firstSeries q q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound
      (-q) (q ^ 2) 1 hq2
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg
      (-q) (q ^ 2) 1 0).trans (hC₁ 0)
  have hrealBase : ‖(((‖q‖ : ℝ) : ℂ))‖ < 1 := by
    first | exact hq | (have hsimpa_aux := hq; simp [Complex.norm_real, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [Complex.norm_real, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Complex.norm_real; simpa [Complex.norm_real, chapterDomain] using hq) | (delta chapterDomain; simpa [Complex.norm_real, chapterDomain] using hq) | simpa [Complex.norm_real, chapterDomain] using hq
  have hrealInf : qPochhammerInfinity
      (((‖q‖ : ℝ) : ℂ)) (((‖q‖ : ℝ) : ℂ)) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hrealBase hrealBase
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (((‖q‖ : ℝ) : ℂ)) (((‖q‖ : ℝ) : ℂ)) hrealBase hrealInf
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (Upstream.finiteQPoch (((‖q‖ : ℝ) : ℂ))
        (((‖q‖ : ℝ) : ℂ)) 0)⁻¹).trans (hC₂ 0)
  have hbound : Summable
      (fun n : ℕ => (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) n‖) :=
    (summable_thetaNatTerm q (q ^ 2) hq2).norm.mul_left (C₁ * C₂)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖Entry_3_4_1.firstTerm (diagonalParameter q N) q n‖ ≤
        (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) n‖ := by
    apply Eventually.of_forall
    intro N n
    have ha := diagonalParameter_norm_lt_one hq N
    have hnum :
        ‖Upstream.finiteQPoch
          (-diagonalParameter q N * q) (q ^ 2) n‖ ≤ C₁ := by
      calc
        ‖Upstream.finiteQPoch
            (-diagonalParameter q N * q) (q ^ 2) n‖ =
            ‖Upstream.finiteQPoch
              (diagonalParameter q N * (-q)) (q ^ 2) n‖ := by ring
        _ ≤ Chapter01.Entry_1_7_1.pochDiskMajorant
              (-q) (q ^ 2) 1 n :=
          Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
            (-q) (q ^ 2) (diagonalParameter q N) 1
              (by norm_num) ha.le n
        _ ≤ C₁ := hC₁ n
    have hdenParameter :
        ‖diagonalParameter q N * q‖ ≤ ‖q‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right ha.le (norm_nonneg q)
    have hden :
        ‖(Upstream.finiteQPoch
          (diagonalParameter q N * q) q (2 * n))⁻¹‖ ≤ C₂ :=
      (Entry_3_4_3.norm_inv_finiteQPoch_le_real_minorant
        (diagonalParameter q N * q) q ‖q‖
        (norm_nonneg q) hq hq hdenParameter (2 * n)).trans (hC₂ (2 * n))
    have hapow : ‖diagonalParameter q N‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ha.le
    have hweight : ‖q‖ ^ (n ^ 2) =
        ‖thetaNatTerm q (q ^ 2) n‖ := by
      simpa only [norm_mul, norm_pow, norm_one, one_mul, one_pow] using
        congrArg norm (Entry_3_4_1.quadraticWeight_eq_thetaNatTerm
          1 q n)
    rw [Entry_3_4_1.firstTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow]
    calc
      ‖Upstream.finiteQPoch
            (-diagonalParameter q N * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch
            (diagonalParameter q N * q) q (2 * n))⁻¹‖ *
          ‖diagonalParameter q N‖ ^ n * ‖q‖ ^ (n ^ 2) ≤
        C₁ * C₂ * 1 * ‖q‖ ^ (n ^ 2) := by gcongr
      _ = (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) n‖ := by
        rw [← hweight]
        ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_entry341_firstTerm_diagonalParameter hq) hdominated
  simpa [Entry_3_4_1.firstSeries] using ht

/-- The real radial parameter used in `diagonalParameter` is nonnegative. -/
theorem specialParameter_nonneg
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    0 ≤ (Entry_3_4_1.specialParameter q N).re := by
  have hp : 0 ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
  have hp_le : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hdelta : 0 ≤ (1 - ‖q‖) / 2 := by
    have hq' : ‖q‖ < 1 := hq
    linarith
  have hdelta_le : (1 - ‖q‖) / 2 ≤ 1 / 2 := by
    nlinarith [norm_nonneg q]
  rw [Entry_3_4_1.specialParameter]
  simp only [Complex.ofReal_re]
  nlinarith [mul_le_mul hdelta_le hp_le hp (by norm_num : 0 ≤ (1 : ℝ) / 2)]

/-- The initial factor of `(-s;q²)_n` is uniformly bounded away from
zero along the radial sequence. -/
theorem one_le_norm_one_add_specialParameter
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    1 ≤ ‖1 + Entry_3_4_1.specialParameter q N‖ := by
  have hsnonneg := specialParameter_nonneg hq N
  rw [Entry_3_4_1.specialParameter] at hsnonneg ⊢
  change 0 ≤ 1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) at hsnonneg
  rw [show
      1 + (((1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) : ℝ)) : ℂ) =
        (((1 + (1 - ((1 - ‖q‖) / 2) *
          (1 / 2 : ℝ) ^ (N + 1)) : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg]
  · linarith
  · linarith

/-- Splitting the initial factor of the diagonal second-series denominator
leaves a parameter strictly inside the base disk. -/
theorem finiteQPoch_neg_specialParameter_split (q : ℂ) (N m : ℕ) :
    Upstream.finiteQPoch (-Entry_3_4_1.specialParameter q N) (q ^ 2) (m + 1) =
      (1 + Entry_3_4_1.specialParameter q N) *
        Upstream.finiteQPoch
          (-Entry_3_4_1.specialParameter q N * q ^ 2) (q ^ 2) m := by
  have hsplit := finiteQPoch_add
    (-Entry_3_4_1.specialParameter q N) (q ^ 2) 1 m
  simpa [Upstream.finiteQPoch, add_comm] using hsplit

/-- Tannery's theorem passes the diagonal limit through the second source
series.  The apparent boundary parameter `-1` is harmless: its initial
factor is at least one in norm, and after removing it the remaining
parameter has norm at most `|q²|`. -/
theorem tendsto_entry341_secondSeries_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.secondSeries (diagonalParameter q N) q)
      atTop (nhds (Entry_3_4_1.secondSeries q q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound
      (1 / q) q 1 hq
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg
      (1 / q) q 1 0).trans (hC₁ 0)
  have hrealBase : ‖(((‖q ^ 2‖ : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real] using hq2
  have hrealInf : qPochhammerInfinity
      (((‖q ^ 2‖ : ℝ) : ℂ)) (((‖q ^ 2‖ : ℝ) : ℂ)) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hrealBase hrealBase
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (((‖q ^ 2‖ : ℝ) : ℂ)) (((‖q ^ 2‖ : ℝ) : ℂ)) hrealBase hrealInf
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (Upstream.finiteQPoch (((‖q ^ 2‖ : ℝ) : ℂ))
        (((‖q ^ 2‖ : ℝ) : ℂ)) 0)⁻¹).trans (hC₂ 0)
  have hbound : Summable
      (fun m : ℕ => (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (C₁ * C₂ * ‖q‖)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      ‖Entry_3_4_1.secondTerm (diagonalParameter q N) q m‖ ≤
        (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m := by
    apply Eventually.of_forall
    intro N m
    let s : ℂ := Entry_3_4_1.specialParameter q N
    have hslt : ‖s‖ < 1 := Entry_3_4_1.specialParameter_norm_lt_one hq N
    have hs0 : s ≠ 0 := norm_ne_zero_iff.mp
      (ne_of_gt ((norm_nonneg q).trans_lt
        (Entry_3_4_1.norm_lt_specialParameter hq N)))
    have hinvParameter : 1 / diagonalParameter q N = s * (1 / q) := by
      dsimp [s, diagonalParameter]
      field_simp [hq0, hs0]
    have hdenParameter : -q / diagonalParameter q N = -s := by
      dsimp [s, diagonalParameter]
      field_simp [hq0, hs0]
    have hnum :
        ‖Upstream.finiteQPoch
          (1 / diagonalParameter q N) q (2 * (m + 1))‖ ≤ C₁ := by
      rw [hinvParameter]
      exact (Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
        (1 / q) q s 1 (by norm_num) hslt.le (2 * (m + 1))).trans
          (hC₁ (2 * (m + 1)))
    have hshiftParameter : ‖-s * q ^ 2‖ ≤ ‖q ^ 2‖ := by
      rw [norm_mul, norm_neg]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hslt.le (norm_nonneg (q ^ 2))
    have hshiftInv :
        ‖(Upstream.finiteQPoch (-s * q ^ 2) (q ^ 2) m)⁻¹‖ ≤ C₂ :=
      (Entry_3_4_3.norm_inv_finiteQPoch_le_real_minorant
        (-s * q ^ 2) (q ^ 2) ‖q ^ 2‖
        (norm_nonneg (q ^ 2)) hq2 hq2 hshiftParameter m).trans (hC₂ m)
    have hinitialInv : ‖(1 + s)⁻¹‖ ≤ 1 := by
      have hge : 1 ≤ ‖1 + s‖ := by
        simpa [s] using one_le_norm_one_add_specialParameter hq N
      rw [norm_inv]
      calc
        ‖1 + s‖⁻¹ ≤ (1 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
        _ = 1 := inv_one
    have hden :
        ‖(Upstream.finiteQPoch
          (-q / diagonalParameter q N) (q ^ 2) (m + 1))⁻¹‖ ≤ C₂ := by
      rw [hdenParameter, finiteQPoch_neg_specialParameter_split]
      rw [mul_inv, norm_mul]
      calc
        ‖(1 + s)⁻¹‖ *
            ‖(Upstream.finiteQPoch (-s * q ^ 2) (q ^ 2) m)⁻¹‖ ≤
          1 * C₂ := mul_le_mul hinitialInv hshiftInv (norm_nonneg _) (by norm_num)
        _ = C₂ := one_mul C₂
    rw [Entry_3_4_1.secondTerm, div_eq_mul_inv, norm_mul, norm_mul,
      norm_pow, pow_succ]
    calc
      ‖Upstream.finiteQPoch
            (1 / diagonalParameter q N) q (2 * (m + 1))‖ *
          ‖(Upstream.finiteQPoch
            (-q / diagonalParameter q N) (q ^ 2) (m + 1))⁻¹‖ *
          (‖q‖ ^ m * ‖q‖) ≤
        C₁ * C₂ * (‖q‖ ^ m * ‖q‖) := by gcongr
      _ = (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_entry341_secondTerm_diagonalParameter hq hq0) hdominated
  simpa [Entry_3_4_1.secondSeries] using ht

/-! ## Continuity of the source right side -/

/-- Jacobi's product formula makes a theta function continuous when its two
moving parameters have a fixed product in the open unit disk. -/
theorem tendsto_ramanujanTheta_fixedProduct
    {x y : ℕ → ℂ} {x₀ y₀ Q : ℂ}
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hx : Tendsto x atTop (nhds x₀))
    (hy : Tendsto y atTop (nhds y₀))
    (hx0 : x₀ ≠ 0) (hy0 : y₀ ≠ 0)
    (hxn : ∀ N, x N ≠ 0) (hyn : ∀ N, y N ≠ 0)
    (hprod : ∀ N, x N * y N = Q) (hprod0 : x₀ * y₀ = Q) :
    Tendsto (fun N : ℕ => ramanujanTheta (x N) (y N))
      atTop (nhds (ramanujanTheta x₀ y₀)) := by
  have hpx : Tendsto
      (fun N : ℕ => qPochhammerInfinity (-x N) Q)
      atTop (nhds (qPochhammerInfinity (-x₀) Q)) := by
    simpa using Chapter01.Entry_1_7_4.tendsto_qPochhammerInfinity_parameter
      (c := (-1 : ℂ)) hQ hQ0 hx
  have hpy : Tendsto
      (fun N : ℕ => qPochhammerInfinity (-y N) Q)
      atTop (nhds (qPochhammerInfinity (-y₀) Q)) := by
    simpa using Chapter01.Entry_1_7_4.tendsto_qPochhammerInfinity_parameter
      (c := (-1 : ℂ)) hQ hQ0 hy
  have hp := (hpx.mul hpy).mul
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => qPochhammerInfinity Q Q) atTop
      (nhds (qPochhammerInfinity Q Q)))
  rw [ramanujanTheta_eq_thetaProduct x₀ y₀ hx0 hy0
    (by simpa [hprod0] using hQ)]
  unfold ramanujanThetaProduct
  rw [hprod0]
  apply hp.congr'
  apply Eventually.of_forall
  intro N
  symm
  change ramanujanTheta (x N) (y N) =
    qPochhammerInfinity (-x N) Q *
      qPochhammerInfinity (-y N) Q * qPochhammerInfinity Q Q
  rw [ramanujanTheta_eq_thetaProduct (x N) (y N) (hxn N) (hyn N)
    (by simpa [hprod N] using hQ)]
  unfold ramanujanThetaProduct
  rw [hprod N]

/-- The theta denominator in Entry 3.4.1 converges to `f(q,q)`. -/
theorem tendsto_diagonal_denominatorTheta
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ => ramanujanTheta (diagonalParameter q N)
        (q ^ 2 / diagonalParameter q N))
      atTop (nhds (ramanujanTheta q q)) := by
  have ha := tendsto_diagonalParameter q
  have hinv := ha.inv₀ hq0
  have hy : Tendsto
      (fun N : ℕ => q ^ 2 / diagonalParameter q N)
      atTop (nhds q) := by
    convert hinv.const_mul (q ^ 2) using 1 <;> (try rfl) <;> field_simp [hq0] <;> ring
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  apply tendsto_ramanujanTheta_fixedProduct hq2 (pow_ne_zero 2 hq0)
    ha hy hq0 hq0
  · intro N
    exact norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
      (norm_q_lt_diagonalParameter hq hq0 N)))
  · intro N
    exact div_ne_zero (pow_ne_zero 2 hq0)
      (norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
        (norm_q_lt_diagonalParameter hq hq0 N))))
  · intro N
    field_simp [norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
      (norm_q_lt_diagonalParameter hq hq0 N)))]
  · ring

/-- The first theta numerator in Entry 3.4.1 converges at `a=q`. -/
theorem tendsto_diagonal_firstNumeratorTheta
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ => ramanujanTheta
        (diagonalParameter q N ^ 3 * q ^ 2)
        ((diagonalParameter q N)⁻¹ ^ 3 * q ^ 4))
      atTop (nhds (ramanujanTheta (q ^ 5) q)) := by
  have ha := tendsto_diagonalParameter q
  have hinv := ha.inv₀ hq0
  have hx : Tendsto
      (fun N : ℕ => diagonalParameter q N ^ 3 * q ^ 2)
      atTop (nhds (q ^ 5)) := by
    convert (ha.pow 3).mul_const (q ^ 2) using 1 <;> (try rfl) <;> ring
  have hy : Tendsto
      (fun N : ℕ => (diagonalParameter q N)⁻¹ ^ 3 * q ^ 4)
      atTop (nhds q) := by
    convert (hinv.pow 3).mul_const (q ^ 4) using 1 <;> (try rfl) <;> field_simp [hq0] <;> ring
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  apply tendsto_ramanujanTheta_fixedProduct hq6 (pow_ne_zero 6 hq0)
    hx hy (pow_ne_zero 5 hq0) hq0
  · intro N
    exact mul_ne_zero
      (pow_ne_zero 3 (norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
        (norm_q_lt_diagonalParameter hq hq0 N))))) (pow_ne_zero 2 hq0)
  · intro N
    exact mul_ne_zero
      (pow_ne_zero 3 (inv_ne_zero (norm_ne_zero_iff.mp
        (ne_of_gt ((norm_nonneg q).trans_lt
          (norm_q_lt_diagonalParameter hq hq0 N)))))) (pow_ne_zero 4 hq0)
  · intro N
    have ha0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
      (norm_q_lt_diagonalParameter hq hq0 N)))
    field_simp [ha0, hq0]
  · ring

/-- The second theta numerator in Entry 3.4.1 converges at `a=q`. -/
theorem tendsto_diagonal_secondNumeratorTheta
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ => ramanujanTheta
        (diagonalParameter q N ^ 3 * q ^ 4)
        ((diagonalParameter q N)⁻¹ ^ 3 * q ^ 2))
      atTop (nhds (ramanujanTheta (q ^ 7) q⁻¹)) := by
  have ha := tendsto_diagonalParameter q
  have hinv := ha.inv₀ hq0
  have hx : Tendsto
      (fun N : ℕ => diagonalParameter q N ^ 3 * q ^ 4)
      atTop (nhds (q ^ 7)) := by
    convert (ha.pow 3).mul_const (q ^ 4) using 1 <;> (try rfl) <;> ring
  have hy : Tendsto
      (fun N : ℕ => (diagonalParameter q N)⁻¹ ^ 3 * q ^ 2)
      atTop (nhds q⁻¹) := by
    convert (hinv.pow 3).mul_const (q ^ 2) using 1 <;> (try rfl) <;> field_simp [hq0] <;> ring
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  apply tendsto_ramanujanTheta_fixedProduct hq6 (pow_ne_zero 6 hq0)
    hx hy (pow_ne_zero 7 hq0) (inv_ne_zero hq0)
  · intro N
    exact mul_ne_zero
      (pow_ne_zero 3 (norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
        (norm_q_lt_diagonalParameter hq hq0 N))))) (pow_ne_zero 4 hq0)
  · intro N
    exact mul_ne_zero
      (pow_ne_zero 3 (inv_ne_zero (norm_ne_zero_iff.mp
        (ne_of_gt ((norm_nonneg q).trans_lt
          (norm_q_lt_diagonalParameter hq hq0 N)))))) (pow_ne_zero 2 hq0)
  · intro N
    have ha0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt
      (norm_q_lt_diagonalParameter hq hq0 N)))
    field_simp [ha0, hq0]
  · field_simp [hq0]

/-- The entire theta numerator of Entry 3.4.1 is continuous at the
diagonal. -/
theorem tendsto_diagonal_thetaCombination
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.thetaCombination
        (diagonalParameter q N) q)
      atTop (nhds (Entry_3_4_1.thetaCombination q q)) := by
  have ha := tendsto_diagonalParameter q
  have hfirst := tendsto_diagonal_firstNumeratorTheta hq hq0
  have hsecond := tendsto_diagonal_secondNumeratorTheta hq hq0
  unfold Entry_3_4_1.thetaCombination
  convert hfirst.add (ha.mul hsecond) using 1 <;> (try rfl) <;> field_simp [hq0] <;> ring

/-- The source-product denominator at `a=q` is nonzero. -/
theorem sourceProductDenominator_diagonal_ne_zero
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Entry_3_4_1.sourceProductDenominator q q ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hp₁ : qPochhammerInfinity (q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq
  have hstep := qPochhammerInfinity_one_step (-1 : ℂ) (q ^ 2) hq2
  have hp₂ : qPochhammerInfinity (-1) (q ^ 2) ≠ 0 := by
    rw [hstep]
    exact mul_ne_zero (by norm_num) (by
      simpa only [neg_one_mul] using
        qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2)
  have htheta : ramanujanTheta q q ≠ 0 := by
    rw [ramanujanTheta_eq_thetaProduct q q hq0 hq0 (by
      simpa [pow_two] using hq2)]
    unfold ramanujanThetaProduct
    rw [show q * q = q ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2))
      (eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)
  unfold Entry_3_4_1.sourceProductDenominator
  rw [show q * q = q ^ 2 by ring,
    show -q / q = -1 by field_simp [hq0],
    show q ^ 2 / q = q by field_simp [hq0]]
  exact mul_ne_zero (mul_ne_zero hp₁ hp₂) htheta

/-- The source right side of Entry 3.4.1 is continuous along the regular
diagonal sequence. -/
theorem tendsto_entry341_sourceRight_diagonalParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        Chapter01.Entry_1_6_6.psi q *
            Entry_3_4_1.thetaCombination (diagonalParameter q N) q /
          Entry_3_4_1.sourceProductDenominator
            (diagonalParameter q N) q)
      atTop
      (nhds (Chapter01.Entry_1_6_6.psi q *
          Entry_3_4_1.thetaCombination q q /
        Entry_3_4_1.sourceProductDenominator q q)) := by
  have ha := tendsto_diagonalParameter q
  have hinv := ha.inv₀ hq0
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have haq : Tendsto
      (fun N : ℕ => qPochhammerInfinity
        (diagonalParameter q N * q) q)
      atTop (nhds (qPochhammerInfinity (q * q) q)) := by
    simpa [mul_comm] using
      Chapter01.Entry_1_7_4.tendsto_qPochhammerInfinity_parameter
        (c := q) hq hq0 ha
  have hneg : Tendsto
      (fun N : ℕ => qPochhammerInfinity
        (-q / diagonalParameter q N) (q ^ 2))
      atTop (nhds (qPochhammerInfinity (-1) (q ^ 2))) := by
    have ht := Chapter01.Entry_1_7_4.tendsto_qPochhammerInfinity_parameter
      (c := -q) hq2 (pow_ne_zero 2 hq0) hinv
    convert ht using 1 <;> (try rfl) <;> field_simp [hq0] <;> ring
  have hthetaDen := tendsto_diagonal_denominatorTheta hq hq0
  have hden : Tendsto
      (fun N : ℕ => Entry_3_4_1.sourceProductDenominator
        (diagonalParameter q N) q)
      atTop (nhds (Entry_3_4_1.sourceProductDenominator q q)) := by
    unfold Entry_3_4_1.sourceProductDenominator
    convert (haq.mul hneg).mul hthetaDen using 1 <;> (try rfl) <;>
      field_simp [hq0] <;> ring
  have hthetaNum := tendsto_diagonal_thetaCombination hq hq0
  exact (tendsto_const_nhds.mul hthetaNum).div hden
    (sourceProductDenominator_diagonal_ne_zero hq hq0)

/-- The regular-locus Entry 3.4.1 identity extends to its removable
diagonal endpoint `a=q`. -/
theorem entry341_statement_diagonal
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Entry_3_4_1.statement q q := by
  have hfirst := tendsto_entry341_firstSeries_diagonalParameter hq
  have hsecond := tendsto_entry341_secondSeries_diagonalParameter hq hq0
  have hleft := hfirst.add hsecond
  have hright := tendsto_entry341_sourceRight_diagonalParameter hq hq0
  have hrightAsLeft : Tendsto
      (fun N : ℕ =>
        Chapter01.Entry_1_6_6.psi q *
            Entry_3_4_1.thetaCombination (diagonalParameter q N) q /
          Entry_3_4_1.sourceProductDenominator
            (diagonalParameter q N) q)
      atTop
      (nhds (Entry_3_4_1.firstSeries q q +
        Entry_3_4_1.secondSeries q q)) := by
    apply hleft.congr'
    apply Eventually.of_forall
    intro N
    exact entry341_statement_diagonalParameter hq hq0 N
  unfold Entry_3_4_1.statement
  exact tendsto_nhds_unique hrightAsLeft hright

/-! ## Evaluation of the transformed series -/

/-- The general residue-zero block in a three-way q-product split. -/
private theorem parameterResidueHasProd_zero
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    HasProd (fun n : ℕ => qPochhammerFactor x Q (n * 3))
      (qPochhammerInfinity x (Q ^ 3)) := by
  have hQ3 : ‖Q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  refine (qPochhammer_converges x (Q ^ 3) hQ3).congr_fun ?_
  intro n
  simp only [qPochhammerFactor]
  congr 2
  rw [Nat.mul_comm]
  exact pow_mul Q 3 n

/-- The general residue-one block in a three-way q-product split. -/
private theorem parameterResidueHasProd_one
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    HasProd (fun n : ℕ => qPochhammerFactor x Q (n * 3 + 1))
      (qPochhammerInfinity (x * Q) (Q ^ 3)) := by
  have hQ3 : ‖Q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  refine (qPochhammer_converges (x * Q) (Q ^ 3) hQ3).congr_fun ?_
  intro n
  simp [qPochhammerFactor, pow_add, pow_mul]
  ring

/-- The general residue-two block in a three-way q-product split. -/
private theorem parameterResidueHasProd_two
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    HasProd (fun n : ℕ => qPochhammerFactor x Q (n * 3 + 2))
      (qPochhammerInfinity (x * Q ^ 2) (Q ^ 3)) := by
  have hQ3 : ‖Q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  refine (qPochhammer_converges (x * Q ^ 2) (Q ^ 3) hQ3).congr_fun ?_
  intro n
  simp [qPochhammerFactor, pow_add, pow_mul]
  ring

/-- Splitting a q-product into its three residue classes, for an arbitrary
first parameter. -/
theorem qPochhammerInfinity_parameter_mod_three
    (x Q : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInfinity x Q =
      qPochhammerInfinity x (Q ^ 3) *
        qPochhammerInfinity (x * Q) (Q ^ 3) *
        qPochhammerInfinity (x * Q ^ 2) (Q ^ 3) := by
  let e := Nat.divModEquiv 3
  have hsource := qPochhammer_converges x Q hQ
  have hpairRaw : HasProd ((qPochhammerFactor x Q) ∘ e.symm)
      (qPochhammerInfinity x Q) := e.symm.hasProd_iff.mpr hsource
  have hpair : HasProd
      (fun p : ℕ × Fin 3 => qPochhammerFactor x Q (p.1 * 3 + p.2))
      (qPochhammerInfinity x Q) := by
    simpa [e, Function.comp_def, Nat.divModEquiv] using hpairRaw
  have hblocks : HasProd
      (fun n : ℕ => ∏' r : Fin 3, qPochhammerFactor x Q (n * 3 + r))
      (qPochhammerInfinity x Q) :=
    hpair.prod_fiberwise fun n => by
      simpa [tprod_fintype] using
        (hasProd_fintype (fun r : Fin 3 => qPochhammerFactor x Q (n * 3 + r)))
  have hblocks' : HasProd
      (fun n : ℕ => qPochhammerFactor x Q (n * 3) *
        qPochhammerFactor x Q (n * 3 + 1) *
        qPochhammerFactor x Q (n * 3 + 2))
      (qPochhammerInfinity x Q) := by
    apply hblocks.congr_fun
    intro n
    rw [tprod_fintype]
    simp [Fin.prod_univ_succ]
    ring
  have htarget := ((parameterResidueHasProd_zero x Q hQ).mul
    (parameterResidueHasProd_one x Q hQ)).mul
      (parameterResidueHasProd_two x Q hQ)
  exact hblocks'.unique htarget

/-- Equation (1.4.13) in the exact specialization needed here. -/
theorem theta_shift_q7_qinv
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    q * ramanujanTheta (q ^ 7) q⁻¹ = ramanujanTheta q (q ^ 5) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hleft := ramanujanTheta_eq_thetaProduct
    (q ^ 7) q⁻¹ (pow_ne_zero 7 hq0) (inv_ne_zero hq0) (by
      convert hq6 using 1 <;> (try rfl) <;> field_simp [hq0] <;> ring)
  have hright := ramanujanTheta_eq_thetaProduct
    q (q ^ 5) hq0 (pow_ne_zero 5 hq0) (by
      simpa [show q * q ^ 5 = q ^ 6 by ring] using hq6)
  have hstepInv := qPochhammerInfinity_one_step (-q⁻¹) (q ^ 6) hq6
  have hstepQ := qPochhammerInfinity_one_step (-q) (q ^ 6) hq6
  rw [hleft, hright]
  unfold ramanujanThetaProduct
  rw [show q ^ 7 * q⁻¹ = q ^ 6 by field_simp [hq0],
    show q * q ^ 5 = q ^ 6 by ring]
  rw [show (-q⁻¹) * q ^ 6 = -q ^ 5 by field_simp [hq0]] at hstepInv
  rw [show (-q) * q ^ 6 = -q ^ 7 by ring] at hstepQ
  rw [hstepInv, hstepQ]
  field_simp [hq0]
  ring

/-- At the diagonal, the two theta terms in Entry 3.4.1 coincide. -/
theorem thetaCombination_diagonal_eq_two
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Entry_3_4_1.thetaCombination q q =
      2 * ramanujanTheta q (q ^ 5) := by
  unfold Entry_3_4_1.thetaCombination
  rw [show q ^ 3 * q ^ 2 = q ^ 5 by ring,
    show q⁻¹ ^ 3 * q ^ 4 = q by field_simp [hq0],
    show q ^ 3 * q ^ 4 = q ^ 7 by ring,
    show q⁻¹ ^ 3 * q ^ 2 = q⁻¹ by field_simp [hq0],
    RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm (q ^ 5) q,
    theta_shift_q7_qinv hq hq0]
  ring

/-- The theta product appearing at the diagonal factors through
`(-q;q²)_∞` and `ψ(-q³)`. -/
theorem theta_q_q5_eq_negOdd_mul_psiNeg3
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta q (q ^ 5) =
      qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta := ramanujanTheta_eq_thetaProduct
    q (q ^ 5) hq0 (pow_ne_zero 5 hq0) (by
      simpa [show q * q ^ 5 = q ^ 6 by ring] using hq6)
  have hsplit := qPochhammerInfinity_parameter_mod_three
    (-q) (q ^ 2) hq2
  have hq3 : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q ^ 3) hq3
  have hrecip := Chapter01.Entry_1_5_3.reciprocalProduct (-q ^ 3) hq3
  rw [show (-q ^ 3) ^ 2 = q ^ 6 by ring,
    show -(-q ^ 3) = q ^ 3 by ring] at hpsi
  unfold psiNeg3
  rw [htheta]
  unfold ramanujanThetaProduct
  rw [show q * q ^ 5 = q ^ 6 by ring]
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring,
    show (-q) * q ^ 2 = -q ^ 3 by ring,
    show (-q) * (q ^ 2) ^ 2 = -q ^ 5 by ring] at hsplit
  rw [hpsi]
  have hrecip' :
      qPochhammerInfinity (q ^ 3) (-q ^ 3) *
        qPochhammerInfinity (-q ^ 3) (q ^ 6) = 1 := by
    simpa [show (-q ^ 3) ^ 2 = q ^ 6 by ring] using hrecip
  rw [hsplit]
  calc
    qPochhammerInfinity (-q) (q ^ 6) *
          qPochhammerInfinity (-q ^ 5) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) =
        (qPochhammerInfinity (-q) (q ^ 6) *
          qPochhammerInfinity (-q ^ 5) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 6)) * 1 := by ring
    _ = (qPochhammerInfinity (-q) (q ^ 6) *
          qPochhammerInfinity (-q ^ 5) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 6)) *
        (qPochhammerInfinity (q ^ 3) (-q ^ 3) *
          qPochhammerInfinity (-q ^ 3) (q ^ 6)) := by rw [hrecip']
    _ =
        (qPochhammerInfinity (-q) (q ^ 6) *
          qPochhammerInfinity (-q ^ 3) (q ^ 6) *
          qPochhammerInfinity (-q ^ 5) (q ^ 6)) *
          (qPochhammerInfinity (q ^ 6) (q ^ 6) *
            qPochhammerInfinity (q ^ 3) (-q ^ 3)) := by
      ring
    _ = (qPochhammerInfinity (-q) (q ^ 6) *
          qPochhammerInfinity (-q ^ 3) (q ^ 6) *
          qPochhammerInfinity (-q ^ 5) (q ^ 6)) *
        (qPochhammerInfinity (q ^ 6) (q ^ 6) *
          qPochhammerInfinity (q ^ 3) (-q ^ 3)) := rfl

/-- `ψ(-q³)` is nonzero on the chapter disk. -/
theorem psiNeg3_ne_zero
    {q : ℂ} (hq : chapterDomain q) : psiNeg3 q ≠ 0 := by
  have hq3 : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold psiNeg3
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q ^ 3) hq3,
    show (-q ^ 3) ^ 2 = q ^ 6 by ring,
    show -(-q ^ 3) = q ^ 3 by ring]
  exact mul_ne_zero
    (eulerPochhammerInfinity_ne_zero (q ^ 6) hq6)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 3) (-q ^ 3) (by simpa [norm_pow] using hq3) hq3)

/-- Product simplification of the diagonal right side of Entry 3.4.1. -/
theorem diagonal_sourceRight_evaluation
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.Entry_1_6_6.psi q * Entry_3_4_1.thetaCombination q q /
        Entry_3_4_1.sourceProductDenominator q q =
      (1 - q) * qPochhammerInfinity q (q ^ 2) *
        (psiNeg3 q / Chapter01.Entry_1_4_9.phiNeg q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsourceDen := sourceProductDenominator_diagonal_ne_zero hq hq0
  have hphi := Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq
  have hpsiNeg := psiNeg3_ne_zero hq
  have hC : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
  have hB : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  have hM : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  have hA : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hD : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  have hPq2 : qPochhammerInfinity (q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq
  have hthetaqq : ramanujanTheta q q =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    rw [ramanujanTheta_eq_thetaProduct q q hq0 hq0 (by
      simpa [pow_two] using hq2)]
    unfold ramanujanThetaProduct
    rw [show q * q = q ^ 2 by ring]
  have hnegOne : qPochhammerInfinity (-1) (q ^ 2) =
      2 * qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert qPochhammerInfinity_one_step (-1 : ℂ) (q ^ 2) hq2 using 1 <;> (try rfl) <;>
      norm_num
  have hsourceExpanded : Entry_3_4_1.sourceProductDenominator q q =
      qPochhammerInfinity (q ^ 2) q *
        (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)) *
        (qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2)) := by
    unfold Entry_3_4_1.sourceProductDenominator
    rw [show q * q = q ^ 2 by ring,
      show -q / q = -1 by field_simp [hq0],
      show q ^ 2 / q = q by field_simp [hq0],
      hnegOne, hthetaqq]
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq
  have hphiProduct := Chapter01.Entry_1_4_9.phiNeg_mul_neg_product q hq
  have hstep := qPochhammerInfinity_one_step q q hq
  have hstep' : qPochhammerInfinity q q =
      (1 - q) * qPochhammerInfinity (q ^ 2) q := by
    simpa [pow_two] using hstep
  have hsplitNeg := qPochhammerInfinity_even_odd (-q) q hq
  have hsplitNeg' : qPochhammerInfinity (-q) q =
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    simpa [show (-q) * q = -q ^ 2 by ring] using hsplitNeg
  have hrecip := Chapter01.Entry_1_5_3.reciprocalProduct q hq
  have hunit : qPochhammerInfinity q (q ^ 2) *
      qPochhammerInfinity (-q) (q ^ 2) *
      qPochhammerInfinity (-q ^ 2) (q ^ 2) = 1 := by
    calc
      qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2) =
          qPochhammerInfinity q (q ^ 2) *
            (qPochhammerInfinity (-q) (q ^ 2) *
              qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring
      _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q := by rw [← hsplitNeg']
      _ = 1 := by simpa [mul_comm] using hrecip
  rw [show (1 - q) * qPochhammerInfinity q (q ^ 2) *
        (psiNeg3 q / Chapter01.Entry_1_4_9.phiNeg q) =
      ((1 - q) * qPochhammerInfinity q (q ^ 2) * psiNeg3 q) /
        Chapter01.Entry_1_4_9.phiNeg q by field_simp [hphi]]
  apply (div_eq_div_iff hsourceDen hphi).2
  rw [thetaCombination_diagonal_eq_two hq hq0,
    theta_q_q5_eq_negOdd_mul_psiNeg3 hq hq0,
    hsourceExpanded, hpsi]
  calc
    (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-q) q) *
          (2 * (qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q)) *
          Chapter01.Entry_1_4_9.phiNeg q =
        2 * qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q *
          (Chapter01.Entry_1_4_9.phiNeg q *
            qPochhammerInfinity (-q) q) := by ring
    _ = 2 * qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q *
          qPochhammerInfinity q q := by rw [hphiProduct]
    _ = 2 * qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q *
          ((1 - q) * qPochhammerInfinity (q ^ 2) q) := by rw [hstep']
    _ = (2 * qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q *
          ((1 - q) * qPochhammerInfinity (q ^ 2) q)) * 1 := by ring
    _ = (2 * qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) * psiNeg3 q *
          ((1 - q) * qPochhammerInfinity (q ^ 2) q)) *
        (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by rw [hunit]
    _ = ((1 - q) * qPochhammerInfinity q (q ^ 2) * psiNeg3 q) *
          (qPochhammerInfinity (q ^ 2) q *
            (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)) *
            (qPochhammerInfinity (-q) (q ^ 2) *
              qPochhammerInfinity (-q) (q ^ 2) *
              qPochhammerInfinity (q ^ 2) (q ^ 2))) := by
      ring

/-- Entry 3.4.1 evaluates the transformed series in (3.4.9). -/
theorem transformedSeries_evaluation
    {q : ℂ} (hq : chapterDomain q) :
    transformedSeries q = qPochhammerInfinity q (q ^ 2) *
      (psiNeg3 q / Chapter01.Entry_1_4_9.phiNeg q) := by
  by_cases hq0 : q = 0
  · subst q
    have hseries : transformedSeries 0 = 1 := by
      rw [transformedSeries, tsum_eq_single 0]
      · simp [transformedTerm]
      · intro n hn
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [transformedTerm]
    have hpsi0 : Chapter01.Entry_1_6_6.psi 0 = 1 := by
      have h := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0
        (by norm_num [Chapter01.Entry_1_6_6.chapterDomain])
      simpa [qPochhammerInfinity, qPochhammerFactor] using h
    rw [hseries]
    simp [psiNeg3, hpsi0, Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]
  have hdiag := entry341_statement_diagonal hq hq0
  unfold Entry_3_4_1.statement at hdiag
  rw [firstSeries_specialization q hq,
    secondSeries_specialization q hq0,
    diagonal_sourceRight_evaluation hq hq0] at hdiag
  have hone : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    subst q
    norm_num [chapterDomain] at hq
  apply mul_left_cancel₀ hone
  simpa [mul_assoc] using hdiag

/-! ## The Euler transformation (1.2.10) -/

/-- The right series in standard Heine notation is another `₂φ₁`. -/
theorem standardHeine_rightSeries_eq_leftSeries
    (a b c Q t : ℂ) :
    Chapter01.StandardHeine.rightSeries a b c Q t =
      Chapter01.StandardHeine.leftSeries (c / b) t (a * t) Q b := by
  rw [Chapter01.StandardHeine.rightSeries,
    Chapter01.StandardHeine.leftSeries]
  apply tsum_congr
  intro n
  unfold Chapter01.StandardHeine.rightTerm
    Chapter01.StandardHeine.leftTerm
  ring

/-- The two upper parameters of a standard `₂φ₁` may be swapped. -/
theorem standardHeine_leftSeries_swap (a b c Q t : ℂ) :
    Chapter01.StandardHeine.leftSeries a b c Q t =
      Chapter01.StandardHeine.leftSeries b a c Q t := by
  rw [Chapter01.StandardHeine.leftSeries,
    Chapter01.StandardHeine.leftSeries]
  apply tsum_congr
  intro n
  unfold Chapter01.StandardHeine.leftTerm
  ring

/-- Standard Heine in ordinary quotient form when all four infinite
products are nonzero. -/
theorem standardHeine_transformation
    (a b c Q t : ℂ)
    (hQ : ‖Q‖ < 1) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1)
    (hc : Chapter01.StandardHeine.DenominatorAdmissible c Q)
    (hat : Chapter01.StandardHeine.DenominatorAdmissible (a * t) Q)
    (hPc : qPochhammerInfinity c Q ≠ 0)
    (hPt : qPochhammerInfinity t Q ≠ 0) :
    Chapter01.StandardHeine.leftSeries a b c Q t =
      qPochhammerInfinity b Q * qPochhammerInfinity (a * t) Q /
          (qPochhammerInfinity c Q * qPochhammerInfinity t Q) *
        Chapter01.StandardHeine.leftSeries (c / b) t (a * t) Q b := by
  have hcross := Chapter01.StandardHeine.transformation_crossMultiplied
    a b c Q t hQ hb hb0 ht hc hat
  rw [standardHeine_rightSeries_eq_leftSeries] at hcross
  have hden : qPochhammerInfinity c Q * qPochhammerInfinity t Q ≠ 0 :=
    mul_ne_zero hPc hPt
  field_simp [hden]
  linear_combination hcross

/-- The two successive standard-Heine transformations giving Euler's
`₂φ₁` transformation, specialized to the parameters of Entry 3.4.5. -/
theorem specializedEuler_auxiliary
    {q α : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hα0 : α ≠ 0) (hαq : ‖α * q‖ < 1)
    (hd : ‖-α / q‖ < 1) :
    Chapter01.StandardHeine.leftSeries α (-q) (q ^ 3) (q ^ 2) q =
      qPochhammerInfinity (-α / q) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2) *
        Chapter01.StandardHeine.leftSeries
          (q ^ 3 / α) (-q ^ 2) (q ^ 3) (q ^ 2) (-α / q) := by
  let Q : ℂ := q ^ 2
  let b : ℂ := -q
  let c : ℂ := q ^ 3
  let z : ℂ := q
  let d : ℂ := -α / q
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hb : ‖b‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [b, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [b, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta b; simpa [b, chapterDomain] using hq) | (delta chapterDomain; simpa [b, chapterDomain] using hq) | simpa [b, chapterDomain] using hq
  have hb0 : b ≠ 0 := by simp [b, hq0]
  have hc : ‖c‖ < 1 := by
    dsimp [c]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hcb : ‖c / b‖ < 1 := by
    have : c / b = -q ^ 2 := by dsimp [c, b]; field_simp [hq0]
    rw [this]
    simpa [Q] using hQ
  have hz : ‖z‖ < 1 := hq
  have hd' : ‖d‖ < 1 := hd
  have hαz : ‖α * z‖ < 1 := hαq
  have hbz : ‖z * b‖ < 1 := by
    dsimp [z, b]
    rw [show q * -q = -(q ^ 2) by ring]
    simpa only [norm_neg] using hQ
  have hnegQ : ‖-q ^ 2‖ < 1 := by
    simpa only [norm_neg] using hQ
  have hden (x : ℂ) (hx : ‖x‖ < 1) :
      Chapter01.StandardHeine.DenominatorAdmissible x Q := by
    intro n
    exact finiteQPoch_ne_zero_of_norm_lt_one x Q hx hQ n
  have hprod (x : ℂ) (hx : ‖x‖ < 1) :
      qPochhammerInfinity x Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one x Q hx hQ
  have h₁ := standardHeine_transformation α b c Q z hQ hb hb0 hz
    (hden c hc) (hden (α * z) hαz) (hprod c hc) (hprod z hz)
  have h₂ := standardHeine_transformation z (c / b) (α * z) Q b
    hQ hcb (div_ne_zero (pow_ne_zero 3 hq0) hb0) hb
    (hden (α * z) hαz) (hden (z * b) hbz)
    (hprod (α * z) hαz) (hprod b hb)
  have hca : ‖c / α * d‖ < 1 := by
    have : c / α * d = z * b := by
      dsimp [c, d, z, b]
      field_simp [hα0, hq0]
    rw [this]
    exact hbz
  have h₃ := standardHeine_transformation (c / α) (c / b) c Q d
    hQ hcb (div_ne_zero (pow_ne_zero 3 hq0) hb0) hd'
    (hden c hc) (hden (c / α * d) hca) (hprod c hc) (hprod d hd')
  have hinner₁ : c / b = -q ^ 2 := by
    dsimp [c, b]
    field_simp [hq0]
  have hinner₂ : α * z / (c / b) = d := by
    dsimp [c, b, z, d]
    field_simp [hq0]
  have hinner₃ : z * b = -q ^ 2 := by dsimp [z, b]; ring
  have hinner₄ : c / (c / b) = b := by
    dsimp [c, b]
    field_simp [hq0]
  have hinner₅ : c / α * d = z * b := by
    dsimp [c, d, z, b]
    field_simp [hα0, hq0]
  have hinner₂' : α * z / (-q ^ 2) = d := by
    rw [← hinner₁]
    exact hinner₂
  have hinner₄' : c / (-q ^ 2) = b := by
    rw [← hinner₁]
    exact hinner₄
  rw [hinner₁] at h₁ h₂ h₃
  rw [hinner₂', hinner₃] at h₂
  rw [hinner₄', hinner₅, hinner₃] at h₃
  have hαP := hprod (α * z) hαz
  have hdP := hprod d hd'
  dsimp [Q, b, c, z, d] at h₁ h₂ h₃ hαP hdP ⊢
  have hαP' : qPochhammerInfinity (q * α) (q ^ 2) ≠ 0 := by
    simpa [mul_comm] using hαP
  have hdP' : qPochhammerInfinity (-(α * q⁻¹)) (q ^ 2) ≠ 0 := by
    convert hdP using 1 <;> (try rfl) <;> field_simp [hq0]
  calc
    Chapter01.StandardHeine.leftSeries α (-q) (q ^ 3) (q ^ 2) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (α * q) (q ^ 2) /
            (qPochhammerInfinity (q ^ 3) (q ^ 2) *
              qPochhammerInfinity q (q ^ 2)) *
          Chapter01.StandardHeine.leftSeries
            (-q ^ 2) q (α * q) (q ^ 2) (-q) := h₁
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (α * q) (q ^ 2) /
            (qPochhammerInfinity (q ^ 3) (q ^ 2) *
              qPochhammerInfinity q (q ^ 2)) *
        (qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) /
            (qPochhammerInfinity (α * q) (q ^ 2) *
              qPochhammerInfinity (-q) (q ^ 2)) *
          Chapter01.StandardHeine.leftSeries
            (-α / q) (-q) (-q ^ 2) (q ^ 2) (-q ^ 2)) := by
      rw [standardHeine_leftSeries_swap (-q ^ 2) q (α * q)
        (q ^ 2) (-q), h₂]
    _ = qPochhammerInfinity (-α / q) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2) *
        Chapter01.StandardHeine.leftSeries
          (q ^ 3 / α) (-q ^ 2) (q ^ 3) (q ^ 2) (-α / q) := by
      rw [standardHeine_leftSeries_swap (-α / q) (-q) (-q ^ 2)
        (q ^ 2) (-q ^ 2)]
      rw [h₃]
      field_simp [hprod (-q) hb, hαP, hαP', hdP, hdP',
        hprod (q ^ 3) hc, hprod (-q ^ 2) hnegQ,
        hprod q hz]
      let X : ℂ :=
        qPochhammerInfinity (-q ^ 2) (q ^ 2) ^ 2 *
            Chapter01.StandardHeine.leftSeries
              (-q) (-(α * q⁻¹)) (-q ^ 2) (q ^ 2) (-q ^ 2) *
          (qPochhammerInfinity (q ^ 3) (q ^ 2))⁻¹ *
        (qPochhammerInfinity q (q ^ 2))⁻¹
      have hminus : qPochhammerInfinity (-q) (q ^ 2) *
          (qPochhammerInfinity (-q) (q ^ 2))⁻¹ = 1 :=
        mul_inv_cancel₀ (hprod (-q) hb)
      have hdelta : qPochhammerInfinity (-(α * q⁻¹)) (q ^ 2) *
          (qPochhammerInfinity (-(α * q⁻¹)) (q ^ 2))⁻¹ = 1 :=
        mul_inv_cancel₀ hdP'
      calc
        _ = (qPochhammerInfinity (-q) (q ^ 2) *
              (qPochhammerInfinity (-q) (q ^ 2))⁻¹) * X := by
          dsimp [X]
          ring
        _ = X := by rw [hminus, one_mul]
        _ = (qPochhammerInfinity (-(α * q⁻¹)) (q ^ 2) *
              (qPochhammerInfinity (-(α * q⁻¹)) (q ^ 2))⁻¹) * X := by
          rw [hdelta, one_mul]
        _ = _ := by
          dsimp [X]
          ring

/-! ## Removing the auxiliary Euler parameter -/

/-- A positive radius whose sum with `‖q²‖` remains strictly below one. -/
noncomputable def eulerRadius (q : ℂ) : ℝ :=
  (1 - ‖q ^ 2‖) / 2

/-- The polynomial coordinate `d = -α/q` used in the Euler limit. -/
noncomputable def eulerScaledParameter (q : ℂ) (N : ℕ) : ℂ :=
  ((eulerRadius q : ℝ) : ℂ) * q ^ N

/-- The nonsingular upper parameter approaching zero in the auxiliary
standard-Heine identities. -/
noncomputable def eulerAuxiliaryParameter (q : ℂ) (N : ℕ) : ℂ :=
  -q * eulerScaledParameter q N

/-- Polynomial continuation of the singular transformed Euler summand. -/
noncomputable def eulerRightTerm (q d : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch d (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (q ^ 3) (q ^ 2) n)

/-- Polynomial continuation of the singular transformed Euler series. -/
noncomputable def eulerRightSeries (q d : ℂ) : ℂ :=
  ∑' n : ℕ, eulerRightTerm q d n

theorem eulerRadius_pos {q : ℂ} (hq : chapterDomain q) :
    0 < eulerRadius q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold eulerRadius
  linarith

theorem eulerRadius_lt_one {q : ℂ} (_hq : chapterDomain q) :
    eulerRadius q < 1 := by
  have hnonneg : 0 ≤ ‖q ^ 2‖ := norm_nonneg _
  unfold eulerRadius
  linarith

theorem eulerRadius_add_norm_sq_lt_one
    {q : ℂ} (hq : chapterDomain q) :
    eulerRadius q + ‖q ^ 2‖ < 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  unfold eulerRadius
  linarith

theorem tendsto_eulerScaledParameter_zero
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto (eulerScaledParameter q) atTop (nhds 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  first | exact tendsto_const_nhds.mul hpow | (have hsimpa_aux := tendsto_const_nhds.mul hpow; simp [eulerScaledParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := tendsto_const_nhds.mul hpow; simp [eulerScaledParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta eulerScaledParameter; simpa [eulerScaledParameter] using tendsto_const_nhds.mul hpow) | simpa [eulerScaledParameter] using tendsto_const_nhds.mul hpow

theorem tendsto_eulerAuxiliaryParameter_zero
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto (eulerAuxiliaryParameter q) atTop (nhds 0) := by
  have hmul := (tendsto_const_nhds (x := -q)).mul (tendsto_eulerScaledParameter_zero hq)
  rw [mul_zero] at hmul
  exact hmul

theorem norm_eulerScaledParameter_le
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    ‖eulerScaledParameter q N‖ ≤ eulerRadius q := by
  have hr0 : 0 ≤ eulerRadius q := (eulerRadius_pos hq).le
  have hpow : ‖q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [eulerScaledParameter, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr0, norm_pow]
  simpa using mul_le_mul_of_nonneg_left hpow hr0

theorem eulerScaledParameter_ne_zero
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    eulerScaledParameter q N ≠ 0 := by
  unfold eulerScaledParameter
  exact mul_ne_zero (by exact_mod_cast ne_of_gt (eulerRadius_pos hq))
    (pow_ne_zero N hq0)

theorem eulerAuxiliaryParameter_ne_zero
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    eulerAuxiliaryParameter q N ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr hq0)
    (eulerScaledParameter_ne_zero hq hq0 N)

theorem norm_eulerScaledParameter_lt_one
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    ‖eulerScaledParameter q N‖ < 1 :=
  (norm_eulerScaledParameter_le hq N).trans_lt (eulerRadius_lt_one hq)

theorem eulerAuxiliary_relation
    {q : ℂ} (hq0 : q ≠ 0) (N : ℕ) :
    -eulerAuxiliaryParameter q N / q = eulerScaledParameter q N := by
  unfold eulerAuxiliaryParameter
  field_simp [hq0]

/-- Every finite auxiliary identity is on the regular locus of the three
standard-Heine transformations. -/
theorem specializedEuler_auxiliary_parameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    Chapter01.StandardHeine.leftSeries
        (eulerAuxiliaryParameter q N) (-q) (q ^ 3) (q ^ 2) q =
      qPochhammerInfinity (eulerScaledParameter q N) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2) *
        Chapter01.StandardHeine.leftSeries
          (q ^ 3 / eulerAuxiliaryParameter q N) (-q ^ 2)
          (q ^ 3) (q ^ 2) (eulerScaledParameter q N) := by
  have hd := norm_eulerScaledParameter_lt_one hq N
  have hαq : ‖eulerAuxiliaryParameter q N * q‖ < 1 := by
    rw [eulerAuxiliaryParameter, norm_mul, norm_mul, norm_neg]
    calc
      ‖q‖ * ‖eulerScaledParameter q N‖ * ‖q‖ ≤
          1 * ‖eulerScaledParameter q N‖ * 1 := by
        gcongr <;> first | exact (show ‖q‖ < 1 from hq).le | exact hd.le | positivity
      _ = ‖eulerScaledParameter q N‖ := by ring
      _ < 1 := hd
  have he := specializedEuler_auxiliary hq hq0
    (eulerAuxiliaryParameter_ne_zero hq hq0 N) hαq (by
      rw [eulerAuxiliary_relation hq0 N]
      exact hd)
  rw [eulerAuxiliary_relation hq0 N] at he
  exact he

/-- The singular finite product times its vanishing power is exactly the
polynomial coordinate used in `eulerRightTerm`. -/
theorem euler_singular_finite_product
    {q d : ℂ} (hd0 : d ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (-q ^ 2 / d) (q ^ 2) n * d ^ n =
      Chapter01.Entry_1_3_2.scaledFinitePoch d (q ^ 2) (q ^ 2) n := by
  simpa using
    Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      d (q ^ 2) (q ^ 2) hd0 n

/-- Identification of the singular standard-Heine series with its
polynomial continuation along the auxiliary sequence. -/
theorem euler_singular_series_eq
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    Chapter01.StandardHeine.leftSeries
        (q ^ 3 / eulerAuxiliaryParameter q N) (-q ^ 2)
        (q ^ 3) (q ^ 2) (eulerScaledParameter q N) =
      eulerRightSeries q (eulerScaledParameter q N) := by
  rw [Chapter01.StandardHeine.leftSeries, eulerRightSeries]
  apply tsum_congr
  intro n
  have hd0 := eulerScaledParameter_ne_zero hq hq0 N
  have hparameter :
      q ^ 3 / eulerAuxiliaryParameter q N =
        -q ^ 2 / eulerScaledParameter q N := by
    unfold eulerAuxiliaryParameter
    field_simp [hq0, hd0]
  unfold Chapter01.StandardHeine.leftTerm eulerRightTerm
  rw [hparameter]
  have hs := euler_singular_finite_product (q := q) hd0 n
  calc
    Upstream.finiteQPoch
          (-q ^ 2 / eulerScaledParameter q N) (q ^ 2) n *
          Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            Upstream.finiteQPoch (q ^ 3) (q ^ 2) n) *
          eulerScaledParameter q N ^ n =
        (Upstream.finiteQPoch
            (-q ^ 2 / eulerScaledParameter q N) (q ^ 2) n *
            eulerScaledParameter q N ^ n) *
          Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            Upstream.finiteQPoch (q ^ 3) (q ^ 2) n) := by ring
    _ = _ := by rw [hs]

/-- Fixed summands on the nonsingular side converge as the upper auxiliary
parameter tends to zero. -/
theorem tendsto_euler_leftTerm
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ => Chapter01.StandardHeine.leftTerm
        (eulerAuxiliaryParameter q N) (-q) (q ^ 3) (q ^ 2) q n)
      atTop
      (nhds (Chapter01.StandardHeine.leftTerm
        0 (-q) (q ^ 3) (q ^ 2) q n)) := by
  have hfinite := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) (tendsto_eulerAuxiliaryParameter_zero hq) n
  unfold Chapter01.StandardHeine.leftTerm
  exact (((hfinite.mul_const
      (Upstream.finiteQPoch (-q) (q ^ 2) n)).div_const
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) n)).mul_const (q ^ n))

/-- Fixed polynomial transformed summands converge at `d=0`. -/
theorem tendsto_eulerRightTerm
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ => eulerRightTerm q (eulerScaledParameter q N) n)
      atTop (nhds (eulerRightTerm q 0 n)) := by
  have hscaled : Tendsto
      (fun N : ℕ => Chapter01.Entry_1_3_2.scaledFinitePoch
        (eulerScaledParameter q N) (q ^ 2) (q ^ 2) n)
      atTop
      (nhds (Chapter01.Entry_1_3_2.scaledFinitePoch
        0 (q ^ 2) (q ^ 2) n)) := by
    unfold Chapter01.Entry_1_3_2.scaledFinitePoch
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    exact (tendsto_eulerScaledParameter_zero hq).add_const
      ((q ^ 2) * (q ^ 2) ^ k)
  unfold eulerRightTerm
  exact ((hscaled.mul_const
      (Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n)).div_const
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) n))

/-- The fixed coefficient on the nonsingular side of the Euler limit. -/
noncomputable def eulerLeftCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (q ^ 3) (q ^ 2) n)

/-- The fixed coefficient on the polynomial transformed side. -/
noncomputable def eulerRightCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (q ^ 3) (q ^ 2) n)

theorem standardHeine_euler_leftTerm_eq (q α : ℂ) (n : ℕ) :
    Chapter01.StandardHeine.leftTerm
        α (-q) (q ^ 3) (q ^ 2) q n =
      Upstream.finiteQPoch α (q ^ 2) n *
        eulerLeftCoefficient q n * q ^ n := by
  unfold Chapter01.StandardHeine.leftTerm eulerLeftCoefficient
  ring

theorem eulerRightTerm_eq (q d : ℂ) (n : ℕ) :
    eulerRightTerm q d n =
      Chapter01.Entry_1_3_2.scaledFinitePoch d (q ^ 2) (q ^ 2) n *
        eulerRightCoefficient q n := by
  unfold eulerRightTerm eulerRightCoefficient
  ring

/-- The fixed nonsingular Euler coefficients are uniformly bounded. -/
theorem exists_eulerLeftCoefficient_norm_bound
    {q : ℂ} (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖eulerLeftCoefficient q n‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q) (q ^ 2) hQ
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hQ
      (eulerPochhammerInfinity_ne_zero (q ^ 2) hQ)
  obtain ⟨C₃, hC₃⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 3) (q ^ 2) hQ
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 3) (q ^ 2) hq3 hQ)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-q) (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC₂ 0)
  have hC₃0 : 0 ≤ C₃ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 3) (q ^ 2) 0)⁻¹).trans (hC₃ 0)
  refine ⟨C₁ * C₃ * C₂, by positivity, ?_⟩
  intro n
  rw [eulerLeftCoefficient, div_eq_mul_inv, mul_inv_rev,
    norm_mul, norm_mul]
  calc
    _ ≤ C₁ * (C₃ * C₂) := by
      exact mul_le_mul (hC₁ n)
        (mul_le_mul (hC₃ n) (hC₂ n) (norm_nonneg _) hC₃0)
        (by positivity) hC₁0
    _ = C₁ * C₃ * C₂ := by ring

/-- The fixed transformed Euler coefficients are uniformly bounded. -/
theorem exists_eulerRightCoefficient_norm_bound
    {q : ℂ} (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖eulerRightCoefficient q n‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q ^ 2) (q ^ 2) hQ
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hQ
      (eulerPochhammerInfinity_ne_zero (q ^ 2) hQ)
  obtain ⟨C₃, hC₃⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 3) (q ^ 2) hQ
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 3) (q ^ 2) hq3 hQ)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-q ^ 2) (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC₂ 0)
  have hC₃0 : 0 ≤ C₃ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 3) (q ^ 2) 0)⁻¹).trans (hC₃ 0)
  refine ⟨C₁ * C₃ * C₂, by positivity, ?_⟩
  intro n
  rw [eulerRightCoefficient, div_eq_mul_inv, mul_inv_rev,
    norm_mul, norm_mul]
  calc
    _ ≤ C₁ * (C₃ * C₂) := by
      exact mul_le_mul (hC₁ n)
        (mul_le_mul (hC₃ n) (hC₂ n) (norm_nonneg _) hC₃0)
        (by positivity) hC₁0
    _ = C₁ * C₃ * C₂ := by ring

theorem norm_eulerAuxiliaryParameter_le_one
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    ‖eulerAuxiliaryParameter q N‖ ≤ 1 := by
  rw [eulerAuxiliaryParameter, norm_mul, norm_neg]
  calc
    ‖q‖ * ‖eulerScaledParameter q N‖ ≤ 1 * 1 := by
      gcongr <;> first | exact (show ‖q‖ < 1 from hq).le | exact (norm_eulerScaledParameter_lt_one hq N).le | positivity
    _ = 1 := one_mul 1

/-- Tannery's theorem removes the nonsingular upper parameter from the
left Euler series. -/
theorem tendsto_euler_leftSeries
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => Chapter01.StandardHeine.leftSeries
        (eulerAuxiliaryParameter q N) (-q) (q ^ 3) (q ^ 2) q)
      atTop
      (nhds (Chapter01.StandardHeine.leftSeries
        0 (-q) (q ^ 3) (q ^ 2) q)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound
      1 (q ^ 2) 1 hQ
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg
      1 (q ^ 2) 1 0).trans (hC₁ 0)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_eulerLeftCoefficient_norm_bound hq
  have hbound : Summable
      (fun n : ℕ => (C₁ * C₂) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C₁ * C₂)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖Chapter01.StandardHeine.leftTerm
        (eulerAuxiliaryParameter q N) (-q) (q ^ 3) (q ^ 2) q n‖ ≤
        (C₁ * C₂) * ‖q‖ ^ n := by
    apply Eventually.of_forall
    intro N n
    have hfinite :
        ‖Upstream.finiteQPoch (eulerAuxiliaryParameter q N) (q ^ 2) n‖ ≤
          C₁ := by
      calc
        _ = ‖Upstream.finiteQPoch
              (eulerAuxiliaryParameter q N * 1) (q ^ 2) n‖ := by rw [mul_one]
        _ ≤ Chapter01.Entry_1_7_1.pochDiskMajorant
              1 (q ^ 2) 1 n :=
          Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
            1 (q ^ 2) (eulerAuxiliaryParameter q N) 1
              (by norm_num) (norm_eulerAuxiliaryParameter_le_one hq N) n
        _ ≤ C₁ := hC₁ n
    rw [standardHeine_euler_leftTerm_eq, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ C₁ * C₂ * ‖q‖ ^ n := by
        gcongr
        exact hC₂ n
      _ = (C₁ * C₂) * ‖q‖ ^ n := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_euler_leftTerm hq) hdominated
  simpa [Chapter01.StandardHeine.leftSeries] using ht

/-- Tannery's theorem removes the polynomial coordinate from the
transformed Euler series. -/
theorem tendsto_eulerRightSeries
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => eulerRightSeries q (eulerScaledParameter q N))
      atTop (nhds (eulerRightSeries q 0)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let r : ℝ := eulerRadius q + ‖q ^ 2‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (eulerRadius_pos hq).le (norm_nonneg _)
  have hr1 : r < 1 := eulerRadius_add_norm_sq_lt_one hq
  obtain ⟨C, hC0, hC⟩ := exists_eulerRightCoefficient_norm_bound hq
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖eulerRightTerm q (eulerScaledParameter q N) n‖ ≤
        C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    have hscaled :=
      Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        (eulerScaledParameter q N) (q ^ 2) (q ^ 2) hQ n
    have hbase :
        ‖eulerScaledParameter q N‖ + ‖q ^ 2‖ ≤ r := by
      dsimp [r]
      exact add_le_add (norm_eulerScaledParameter_le hq N) le_rfl
    rw [eulerRightTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul
          (hscaled.trans (pow_le_pow_left₀ (by positivity) hbase n))
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_eulerRightTerm hq) hdominated
  simpa [eulerRightSeries] using ht

/-- The varying Euler product in the transformation tends to one. -/
theorem tendsto_eulerScaledProduct_one
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ => qPochhammerInfinity
        (eulerScaledParameter q N) (q ^ 2))
      atTop (nhds 1) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have ht := Chapter01.Entry_1_7_4.tendsto_qPochhammerInfinity_parameter
    (Q := q ^ 2) (c := 1) hQ (pow_ne_zero 2 hq0)
      (tendsto_eulerScaledParameter_zero hq)
  simpa [qPochhammerInfinity, qPochhammerFactor] using ht

/-- Euler's transformation (1.2.10) after taking the auxiliary parameter
to zero, still in standard-Heine notation. -/
theorem specializedEuler_limit
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.StandardHeine.leftSeries
        0 (-q) (q ^ 3) (q ^ 2) q =
      eulerRightSeries q 0 / qPochhammerInfinity q (q ^ 2) := by
  have hequality (N : ℕ) :
      Chapter01.StandardHeine.leftSeries
          (eulerAuxiliaryParameter q N) (-q) (q ^ 3) (q ^ 2) q =
        qPochhammerInfinity (eulerScaledParameter q N) (q ^ 2) /
            qPochhammerInfinity q (q ^ 2) *
          eulerRightSeries q (eulerScaledParameter q N) := by
    rw [← euler_singular_series_eq hq hq0 N]
    exact specializedEuler_auxiliary_parameter hq hq0 N
  have hleft := tendsto_euler_leftSeries hq
  have hright : Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (eulerScaledParameter q N) (q ^ 2) /
            qPochhammerInfinity q (q ^ 2) *
          eulerRightSeries q (eulerScaledParameter q N))
      atTop
      (nhds (eulerRightSeries q 0 /
        qPochhammerInfinity q (q ^ 2))) := by
    have ht :=
      ((tendsto_eulerScaledProduct_one hq hq0).div_const
        (qPochhammerInfinity q (q ^ 2))).mul
          (tendsto_eulerRightSeries hq)
    convert ht using 1 <;> (try rfl) <;> ring
  exact tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall hequality)) hright

/-- At the polynomial endpoint, the singular numerator supplies the
quadratic power printed in (3.4.9). -/
theorem eulerScaledPoch_zero (q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_3_2.scaledFinitePoch
        0 (q ^ 2) (q ^ 2) n = q ^ (n ^ 2 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ, ih, zero_add]
      have hfactor : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * n + 2) := by
        calc
          q ^ 2 * (q ^ 2) ^ n = (q ^ 2) ^ n * q ^ 2 := by ring
          _ = (q ^ 2) ^ (n + 1) := (pow_succ (q ^ 2) n).symm
          _ = q ^ (2 * (n + 1)) := (pow_mul q 2 (n + 1)).symm
          _ = q ^ (2 * n + 2) := by congr 1 <;> omega
      rw [hfactor, show (n + 1) ^ 2 + (n + 1) =
          (n ^ 2 + n) + (2 * n + 2) by ring]
      exact (pow_add q (n ^ 2 + n) (2 * n + 2)).symm

/-- The limiting nonsingular standard-Heine summand is `(1-q)` times the
source summand. -/
theorem euler_leftTerm_zero_eq
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Chapter01.StandardHeine.leftTerm
        0 (-q) (q ^ 3) (q ^ 2) q n =
      (1 - q) * term q n := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hthree := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 3) (q ^ 2) hq3 hQ n
  have hone : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    subst q
    norm_num [chapterDomain] at hq
  rw [Chapter01.StandardHeine.leftTerm, term,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    Chapter01.Entry_1_4_6.finiteEuler_odd_split]
  field_simp [hEuler, hthree, hone]

/-- Hence the limiting nonsingular series is `(1-q)` times the source
series. -/
theorem euler_leftSeries_zero_eq
    {q : ℂ} (hq : chapterDomain q) :
    Chapter01.StandardHeine.leftSeries
        0 (-q) (q ^ 3) (q ^ 2) q =
      (1 - q) * leftSeries q := by
  rw [Chapter01.StandardHeine.leftSeries, leftSeries, ← tsum_mul_left]
  exact tsum_congr (euler_leftTerm_zero_eq hq)

/-- The polynomial transformed endpoint is `(1-q)` times the series in
equation (3.4.9). -/
theorem eulerRightTerm_zero_eq
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    eulerRightTerm q 0 n = (1 - q) * transformedTerm q n := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hthree := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 3) (q ^ 2) hq3 hQ n
  have hone : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    subst q
    norm_num [chapterDomain] at hq
  rw [eulerRightTerm, transformedTerm, eulerScaledPoch_zero,
    Chapter01.Entry_1_4_6.finiteEuler_odd_split]
  field_simp [hEuler, hthree, hone]

theorem eulerRightSeries_zero_eq
    {q : ℂ} (hq : chapterDomain q) :
    eulerRightSeries q 0 = (1 - q) * transformedSeries q := by
  rw [eulerRightSeries, transformedSeries, ← tsum_mul_left]
  exact tsum_congr (eulerRightTerm_zero_eq hq)

/-- The exact specialization of Euler's transformation used by the source. -/
theorem sourceTransformation
    {q : ℂ} (hq : chapterDomain q) :
    leftSeries q =
      transformedSeries q / qPochhammerInfinity q (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    have hleft : leftSeries 0 = 1 := by
      rw [leftSeries, tsum_eq_single 0]
      · simp [term]
      · intro n hn
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [term]
    have hright : transformedSeries 0 = 1 := by
      rw [transformedSeries, tsum_eq_single 0]
      · simp [transformedTerm]
      · intro n hn
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [transformedTerm]
    rw [hleft, hright]
    simp [qPochhammerInfinity, qPochhammerFactor]
  have heuler := specializedEuler_limit hq hq0
  rw [euler_leftSeries_zero_eq hq, eulerRightSeries_zero_eq hq] at heuler
  have hone : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    subst q
    norm_num [chapterDomain] at hq
  apply mul_left_cancel₀ hone
  calc
    (1 - q) * leftSeries q =
        (1 - q) * transformedSeries q /
          qPochhammerInfinity q (q ^ 2) := heuler
    _ = (1 - q) *
        (transformedSeries q / qPochhammerInfinity q (q ^ 2)) := by ring

/-- Entry 3.4.5 exactly as printed. -/
theorem statement_of_chapterDomain
    {q : ℂ} (hq : chapterDomain q) : statement q := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hprod : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ
  rw [statement, sourceTransformation hq, transformedSeries_evaluation hq]
  field_simp [hprod]

end RNotes.PartII.Chapter03.Entry_3_4_5


