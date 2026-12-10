-- Prove2me | Definitions.hex_ca.hex_9c.Def_RNotes_P2M_PartI_entry_9_3_2_aux
-- name    : RNotes_P2M_PartI_entry_9_3_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T04:03:13.597836+00:00
-- url     : https://prove2.me/theorems/ca9c9c14-0669-52ec-8906-481e43670b27
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_3_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_3_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_3_2_aux of the rnote repository at 84838065.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `entry_9_3_2`: two confluent (Euler × q-binomial)
double sums, following the pattern of `Entry_11_3_4.lean`.

`L := ∑ (-1)^n q^(n²+n) (q;q²)_n / (-q;q)_{2n+1}`,
`R2 := ∑ q^m / (q;q)_m²`.

The two double sums give
`ip(-q)q · L = ip(q)q · ip(q²)(q²) · R2` and
`ip(q)q² · R2 = ∑ (-1)^k q^(k(k+1)/2)`, hence `L = ∑ (-1)^k q^(k(k+1)/2)`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter07.EulerExpansion

/-- The `n`-th summand of the left series of Entry 9.3.2. -/
noncomputable def e932L (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(n*n+n) * qPoch q (q^2) n / qPoch (-q) q (2*n+1)

/-- The `n`-th summand of the left series with `(-q²;q)_{2n}` in place of
`(-q;q)_{2n+1}`. -/
noncomputable def e932L' (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(n*n+n) * qPoch q (q^2) n / qPoch (-q^2) q (2*n)

/-- The `n`-th summand of the right series of Entry 9.3.2. -/
noncomputable def e932R (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(n*(n+1)/2)

/-- The `m`-th summand of the auxiliary series `R2`. -/
noncomputable def e932R2 (q : ℂ) (m : ℕ) : ℂ :=
  q^m / (qPoch q q m)^2

/-- The kernel of the first double sum. -/
noncomputable def e932K (q : ℂ) (n m : ℕ) : ℂ :=
  eTerm (q^2) 1 n * qBinomialTerm (-q) q (q^(2*n+1)) m

/-- The kernel of the second double sum. -/
noncomputable def e932K' (q : ℂ) (m k : ℕ) : ℂ :=
  q^m / qPoch q q m * eTerm q (q^m) k

/-- `e932L' q n = (1+q) · e932L q n` (valid away from the boundary point
`q = -1`, which is excluded by `‖q‖ < 1`). -/
lemma e932L'_eq (q : ℂ) (hq : q ≠ -1) (n : ℕ) : e932L' q n = (1+q) * e932L q n := by
  have h1q : (1:ℂ) + q ≠ 0 := by
    intro h
    apply hq
    linear_combination h
  unfold e932L' e932L
  simp only [e935_poch_eq]
  rw [RNotes.finiteQPoch_succ_head (-q) q (2*n)]
  rw [show (1:ℂ) - (-q) = 1 + q by ring, show (-q) * q = -q^2 by ring]
  rw [mul_div_assoc']
  exact (mul_div_mul_left _ _ h1q).symm

/-- The first kernel is absolutely summable. -/
lemma e932K_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (e932K q)) := by
  have hQ : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨C, hC0, hC⟩ := inv_bound (q^2) hQ
  have he : Summable (fun n : ℕ => ‖eTerm (q^2) 1 n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (eTerm_norm_le (q^2) 1 C hC)
      ((summable_tri ‖(1:ℂ)‖ (q^2) (norm_nonneg _) hQ).mul_left C)
  obtain ⟨C', hC'⟩ := exists_qBinomialCoefficient_norm_bound (-q) q hq
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have hgeom : Summable (fun m : ℕ => C' * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C'
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖eTerm (q^2) 1 p.1‖ * (C' * ‖q‖ ^ p.2)) :=
    he.mul_of_nonneg hgeom (fun _ => norm_nonneg _)
      (fun m => mul_nonneg hC'0 (pow_nonneg (norm_nonneg q) m))
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  change ‖e932K q n m‖ ≤ ‖eTerm (q^2) 1 n‖ * (C' * ‖q‖ ^ m)
  rw [e932K, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hle1 : ‖q‖ ^ (2*n+1) ≤ ‖q‖ := by
    rw [pow_succ]
    have h2 : ‖q‖ ^ (2*n) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖q‖ ^ (2*n) * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg q)
      _ = _ := one_mul _
  rw [qBinomialTerm, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul (hC' m)
    (pow_le_pow_left₀ (pow_nonneg (norm_nonneg q) _) hle1 m)
    (pow_nonneg (pow_nonneg (norm_nonneg q) _) m) hC'0

/-- `ip (q^(2n+1)) q = ip q q / (q;q)_{2n}`. -/
lemma e932_shift_q (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.qPochhammerInfinity (q^(2*n+1)) q =
      RNotes.qPochhammerInfinity q q / Upstream.finiteQPoch q q (2*n) := by
  have hf : Upstream.finiteQPoch q q (2*n) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2*n)
  rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift q q hq (2*n)]
  rw [show q * q^(2*n) = q^(2*n+1) by ring]
  field_simp [hf]

/-- `ip (-(q^(2n+2))) q = ip (-q²) q / (-q²;q)_{2n}`. -/
lemma e932_shift_neg (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.qPochhammerInfinity (-(q^(2*n+2))) q =
      RNotes.qPochhammerInfinity (-q^2) q / Upstream.finiteQPoch (-q^2) q (2*n) := by
  have hf : Upstream.finiteQPoch (-q^2) q (2*n) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
      (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) hq (2*n)
  rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift (-q^2) q hq (2*n)]
  rw [show -q^2 * q^(2*n) = -(q^(2*n+2)) by ring]
  field_simp [hf]

/-- Row sum of the first kernel. -/
lemma e932K_row (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' m, e932K q n m) =
      (RNotes.qPochhammerInfinity (-q^2) q / RNotes.qPochhammerInfinity q q) *
        e932L' q n := by
  have hz : ‖q^(2*n+1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hPq : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hPq2 : RNotes.qPochhammerInfinity (-q^2) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ q
      (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) hq
  have hf1 : Upstream.finiteQPoch q q (2*n) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2*n)
  have hf2 : Upstream.finiteQPoch (-q^2) q (2*n) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
      (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) hq (2*n)
  have hQ2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hB : Upstream.finiteQPoch q (q^2) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one q (q^2) hq hQ2 n
  have hC : Upstream.finiteQPoch (q^2) (q^2) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^2) hQ2 hQ2 n
  calc
    (∑' m, e932K q n m)
        = eTerm (q^2) 1 n *
            (∑' m, qBinomialTerm (-q) q (q^(2*n+1)) m) := by
          unfold e932K
          rw [tsum_mul_left]
    _ = eTerm (q^2) 1 n *
            (RNotes.qPochhammerInfinity ((-q) * q^(2*n+1)) q /
              RNotes.qPochhammerInfinity (q^(2*n+1)) q) := by
          rw [← RNotes.qBinomialSeries,
            RNotes.qBinomialTheorem (-q) q (q^(2*n+1)) hq hz]
    _ = eTerm (q^2) 1 n *
            ((RNotes.qPochhammerInfinity (-q^2) q / Upstream.finiteQPoch (-q^2) q (2*n)) /
              (RNotes.qPochhammerInfinity q q / Upstream.finiteQPoch q q (2*n))) := by
          rw [show (-q) * q^(2*n+1) = -(q^(2*n+2)) by ring,
            e932_shift_neg q hq n, e932_shift_q q hq n]
    _ = (RNotes.qPochhammerInfinity (-q^2) q / RNotes.qPochhammerInfinity q q) *
          e932L' q n := by
          have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
          have hpow : (q^2) ^ (n * (n + 1) / 2) = q ^ (n * n + n) := by
            rw [← pow_mul, htri, show n * (n + 1) = n * n + n by ring]
          rw [RNotes.finiteQPoch_even_odd q q n, show q * q = q^2 by ring]
          simp only [eTerm, e932L', e935_poch_eq, hpow, one_pow]
          field_simp [hf1, hf2, hPq, hPq2, hB, hC]

/-- `ip (q^(2m+2)) (q²) = ip (q²)(q²) / (q²;q²)_m`. -/
lemma e932_shift_q2 (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    RNotes.qPochhammerInfinity (q^(2*m+2)) (q^2) =
      RNotes.qPochhammerInfinity (q^2) (q^2) /
        Upstream.finiteQPoch (q^2) (q^2) m := by
  have hQ2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hf : Upstream.finiteQPoch (q^2) (q^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^2) hQ2 hQ2 m
  rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift (q^2) (q^2) hQ2 m]
  rw [show q^2 * (q^2)^m = q^(2*m+2) by
        rw [← pow_mul, ← pow_add, show 2 + 2*m = 2*m+2 by ring]]
  field_simp [hf]

/-- Column sum of the first kernel. -/
lemma e932K_col (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' n, e932K q n m) =
      RNotes.qPochhammerInfinity (q^2) (q^2) * e932R2 q m := by
  have hQ2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hf1 : Upstream.finiteQPoch q q m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq m
  have hfneg : Upstream.finiteQPoch (-q) q m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q (by rwa [norm_neg]) hq m
  have hfm : Upstream.finiteQPoch (q^2) (q^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^2) hQ2 hQ2 m
  calc
    (∑' n, e932K q n m)
        = (q^m * Upstream.finiteQPoch (-q) q m / Upstream.finiteQPoch q q m) *
            (∑' n, eTerm (q^2) (q^(2*m)) n) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro n
          have hpow : (q^(2*n+1))^m = q^m * (q^(2*m))^n := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            ring
          unfold e932K eTerm qBinomialTerm qBinomialCoefficient
          simp only [one_pow]
          rw [hpow]
          ring
    _ = (q^m * Upstream.finiteQPoch (-q) q m / Upstream.finiteQPoch q q m) *
            RNotes.qPochhammerInfinity (q^(2*m) * q^2) (q^2) := by
          rw [← eSeries, eSeries_eq (q^2) (q^(2*m)) hQ2]
    _ = (q^m * Upstream.finiteQPoch (-q) q m / Upstream.finiteQPoch q q m) *
            (RNotes.qPochhammerInfinity (q^2) (q^2) /
              Upstream.finiteQPoch (q^2) (q^2) m) := by
          rw [show q^(2*m) * q^2 = q^(2*m+2) by ring, e932_shift_q2 q hq m]
    _ = RNotes.qPochhammerInfinity (q^2) (q^2) * e932R2 q m := by
          rw [← RNotes.finiteQPoch_mul_neg q q m]
          simp only [e932R2, e935_poch_eq]
          field_simp [hf1, hfneg]

/-- The second kernel is absolutely summable. -/
lemma e932K'_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (e932K' q)) := by
  obtain ⟨C, hC0, hC⟩ := inv_bound q hq
  obtain ⟨C', hC'0, hC'⟩ := inv_bound q hq
  have hgeom : Summable (fun m : ℕ => C * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have he : Summable (fun k : ℕ => C' * ‖q‖ ^ (k*(k+1)/2)) := by
    simpa using (summable_tri 1 q zero_le_one hq).mul_left C'
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (C * ‖q‖ ^ p.1) * (C' * ‖q‖ ^ (p.2*(p.2+1)/2))) :=
    hgeom.mul_of_nonneg he
      (fun m => mul_nonneg hC0 (pow_nonneg (norm_nonneg q) m))
      (fun k => mul_nonneg hC'0 (pow_nonneg (norm_nonneg q) _))
  apply hmajor.of_norm_bounded
  rintro ⟨m, k⟩
  change ‖e932K' q m k‖ ≤ (C * ‖q‖ ^ m) * (C' * ‖q‖ ^ (k*(k+1)/2))
  rw [e932K', norm_mul]
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  simp only [e935_poch_eq]
  have h1 : ‖q‖ ^ m * ‖(Upstream.finiteQPoch q q m)⁻¹‖ ≤ ‖q‖ ^ m * C :=
    mul_le_mul_of_nonneg_left (hC m) (pow_nonneg (norm_nonneg q) m)
  have h2 : ‖eTerm q (q^m) k‖ ≤ C' * ‖q‖ ^ (k*(k+1)/2) := by
    calc ‖eTerm q (q^m) k‖ ≤ C' * (‖q^m‖^k * ‖q‖^(k*(k+1)/2)) :=
          eTerm_norm_le q (q^m) C' hC' k
      _ ≤ C' * ‖q‖^(k*(k+1)/2) := by
          apply mul_le_mul_of_nonneg_left _ hC'0
          have hqmk : ‖q^m‖^k ≤ 1 := by
            apply pow_le_one₀ (norm_nonneg _)
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
          calc ‖q^m‖^k * ‖q‖^(k*(k+1)/2) ≤ 1 * ‖q‖^(k*(k+1)/2) :=
                mul_le_mul_of_nonneg_right hqmk (pow_nonneg (norm_nonneg q) _)
            _ = _ := one_mul _
  calc ‖q‖ ^ m * ‖(Upstream.finiteQPoch q q m)⁻¹‖ * ‖eTerm q (q^m) k‖
      = (‖q‖ ^ m * ‖(Upstream.finiteQPoch q q m)⁻¹‖) * ‖eTerm q (q^m) k‖ := by ring
    _ ≤ (‖q‖ ^ m * C) * (C' * ‖q‖ ^ (k*(k+1)/2)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg q) m) hC0)
    _ = (C * ‖q‖ ^ m) * (C' * ‖q‖ ^ (k*(k+1)/2)) := by ring

/-- Row sum of the second kernel. -/
lemma e932K'_row (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' k, e932K' q m k) = RNotes.qPochhammerInfinity q q * e932R2 q m := by
  have hf : Upstream.finiteQPoch q q m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq m
  have hshift := RNotes.qPochhammerInfinity_eq_finite_mul_shift q q hq m
  rw [show q * q^m = q^(m+1) by ring] at hshift
  calc
    (∑' k, e932K' q m k)
        = (q^m / Upstream.finiteQPoch q q m) *
            (∑' k, eTerm q (q^m) k) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro k
          unfold e932K'
          simp only [e935_poch_eq]
    _ = (q^m / Upstream.finiteQPoch q q m) *
            RNotes.qPochhammerInfinity (q^m * q) q := by
          rw [← eSeries, eSeries_eq q (q^m) hq]
    _ = RNotes.qPochhammerInfinity q q * e932R2 q m := by
          rw [show q^m * q = q^(m+1) by ring, hshift]
          simp only [e932R2, e935_poch_eq]
          field_simp [hf]

/-- Column sum of the second kernel. -/
lemma e932K'_col (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' m, e932K' q m k) = e932R q k / RNotes.qPochhammerInfinity q q := by
  have hqk : ‖q^(k+1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hf : Upstream.finiteQPoch q q k ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq k
  have hshift := RNotes.qPochhammerInfinity_eq_finite_mul_shift q q hq k
  rw [show q * q^k = q^(k+1) by ring] at hshift
  have h0 : RNotes.qPochhammerInfinity 0 q = 1 := by
    simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  calc
    (∑' m, e932K' q m k)
        = ((-1:ℂ)^k * q^(k*(k+1)/2) / Upstream.finiteQPoch q q k) *
            (∑' m, qBinomialTerm 0 q (q^(k+1)) m) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro m
          have hpow : q^m * (q^m)^k = (q^(k+1))^m := by
            rw [← pow_mul, ← pow_add, ← pow_mul]
            congr 1
            ring
          unfold e932K' eTerm qBinomialTerm qBinomialCoefficient
          simp only [e935_poch_eq]
          have hz0 : Upstream.finiteQPoch 0 q m = 1 := by
            simp [RNotes.Upstream.finiteQPoch]
          rw [hz0, ← hpow]
          ring
    _ = ((-1:ℂ)^k * q^(k*(k+1)/2) / Upstream.finiteQPoch q q k) *
            RNotes.qBinomialSeries 0 q (q^(k+1)) := by
          rw [← RNotes.qBinomialSeries]
    _ = e932R q k / RNotes.qPochhammerInfinity q q := by
          rw [RNotes.qBinomialTheorem 0 q (q^(k+1)) hq hqk, zero_mul, h0]
          simp only [e932R]
          rw [hshift]
          field_simp [hf]

/-- The first double sum. -/
lemma e932_a (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity (-q) q * (∑' n, e932L q n) =
      RNotes.qPochhammerInfinity q q *
        RNotes.qPochhammerInfinity (q^2) (q^2) * (∑' m, e932R2 q m) := by
  have hq1 : q ≠ -1 := by rintro rfl; simp at hq
  have hP := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hK := e932K_summable q hq
  have hrow : (∑' n, ∑' m, e932K q n m) =
      (RNotes.qPochhammerInfinity (-q^2) q / RNotes.qPochhammerInfinity q q) *
        ((1+q) * ∑' n, e932L q n) := by
    rw [tsum_congr (e932K_row q hq), tsum_mul_left,
      tsum_congr (e932L'_eq q hq1), tsum_mul_left]
  have hcol : (∑' m, ∑' n, e932K q n m) =
      RNotes.qPochhammerInfinity (q^2) (q^2) * ∑' m, e932R2 q m := by
    rw [tsum_congr (e932K_col q hq), tsum_mul_left]
  rw [hK.tsum_comm.symm, hcol] at hrow
  have hstep : RNotes.qPochhammerInfinity (-q) q =
      (1+q) * RNotes.qPochhammerInfinity (-q^2) q := by
    have h := RNotes.qPochhammerInfinity_one_step (-q) q hq
    rw [show (1:ℂ) - -q = 1 + q by ring, show -q * q = -q^2 by ring] at h
    exact h
  calc RNotes.qPochhammerInfinity (-q) q * (∑' n, e932L q n)
      = (RNotes.qPochhammerInfinity q q *
          (RNotes.qPochhammerInfinity (-q^2) q / RNotes.qPochhammerInfinity q q)) *
          ((1+q) * ∑' n, e932L q n) := by
        rw [hstep, mul_div_cancel₀ _ hP]; ring
    _ = RNotes.qPochhammerInfinity q q *
          (RNotes.qPochhammerInfinity (q^2) (q^2) * ∑' m, e932R2 q m) := by
        rw [hrow]; ring
    _ = _ := by ring

/-- The second double sum. -/
lemma e932_b (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity q q ^ 2 * (∑' m, e932R2 q m) =
      ∑' k, e932R q k := by
  have hP := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hK := e932K'_summable q hq
  have hrow : (∑' m, ∑' k, e932K' q m k) =
      RNotes.qPochhammerInfinity q q * ∑' m, e932R2 q m := by
    rw [tsum_congr (e932K'_row q hq), tsum_mul_left]
  have hcol : (∑' k, ∑' m, e932K' q m k) =
      (∑' k, e932R q k) / RNotes.qPochhammerInfinity q q := by
    rw [tsum_congr (e932K'_col q hq), tsum_div_const]
  rw [hK.tsum_comm.symm, hcol] at hrow
  calc RNotes.qPochhammerInfinity q q ^ 2 * (∑' m, e932R2 q m)
      = RNotes.qPochhammerInfinity q q *
          (RNotes.qPochhammerInfinity q q * ∑' m, e932R2 q m) := by ring
    _ = RNotes.qPochhammerInfinity q q *
          ((∑' k, e932R q k) / RNotes.qPochhammerInfinity q q) := by rw [hrow]
    _ = _ := mul_div_cancel₀ _ hP

/-- The left series is summable. -/
lemma e932L_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (e932L q) := by
  have hq1 : q ≠ -1 := by rintro rfl; simp at hq
  have h1q : (1:ℂ) + q ≠ 0 := fun h => hq1 (by linear_combination h)
  have hP := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hA : RNotes.qPochhammerInfinity (-q^2) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ q
      (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) hq
  have hK := e932K_summable q hq
  have hrow : ∀ n, Summable (fun m => e932K q n m) := fun n => by
    have hz : ‖q^(2*n+1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    exact (RNotes.qBinomialSeries_summable (-q) q _ hq hz).mul_left _
  have hS : Summable (fun n => ∑' m, e932K q n m) :=
    (hK.hasSum.prod_fiberwise fun n => (hrow n).hasSum).summable
  refine (hS.mul_left
    ((RNotes.qPochhammerInfinity (-q^2) q / RNotes.qPochhammerInfinity q q) * (1+q))⁻¹).congr
    (fun n => ?_)
  rw [e932K_row q hq n, e932L'_eq q hq1 n]
  field_simp

/-- The right series is summable. -/
lemma e932R_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (e932R q) := by
  refine Summable.of_norm_bounded (summable_tri 1 q zero_le_one hq) (fun n => ?_)
  simp [e932R, norm_pow]

/-- The main identity. -/
theorem e932_main (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (e932L q) ∧ Summable (e932R q) ∧
    (∑' n, e932L q n) = ∑' n, e932R q n := by
  refine ⟨e932L_summable q hq, e932R_summable q hq, ?_⟩
  have hN : RNotes.qPochhammerInfinity (-q) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by rwa [norm_neg]) hq
  have hneg := RNotes.qPochhammerInfinity_mul_neg q q hq
  apply mul_left_cancel₀ hN
  calc RNotes.qPochhammerInfinity (-q) q * (∑' n, e932L q n)
      = RNotes.qPochhammerInfinity q q *
          RNotes.qPochhammerInfinity (q^2) (q^2) * (∑' m, e932R2 q m) := e932_a q hq
    _ = RNotes.qPochhammerInfinity (-q) q *
          (RNotes.qPochhammerInfinity q q ^ 2 * (∑' m, e932R2 q m)) := by
        rw [← hneg]; ring
    _ = _ := by rw [e932_b q hq]

end RamanujanLostNotebook.PartI


