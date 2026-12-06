-- Prove2me | Definitions.hex_e0.hex_06.Def_RNotes_PartI_Chapter11_Entry_11_3_3
-- name    : RNotes_PartI_Chapter11_Entry_11_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:42:35.340036+00:00
-- url     : https://prove2.me/theorems/e0067e81-7eba-5dfb-9c15-397d1c4c8314
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_3
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_3 of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_6c.hex_8e.Def_RNotes_PartI_Chapter11_Entry_11_3_1
import Definitions.hex_56.hex_e3.Def_RNotes_PartII_Chapter03_Entry_3_4_4
import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.3.3

Andrews--Berndt, printed p. 254, one-based PDF p. 258 (lost notebook pp. 6, 12).
`H₆` is (11.3.2) (Lean: `H6`), `φ(q) = ∑_{n∈ℤ} q^{n^2}` (Lean: `phi`).

Transcription, `|q| < 1`:

  (11.3.6)  `∑_{n≥0} (-q^2;q^2)_n q^n / (q;q)_{2n+1} = H₆(q^2) / φ(-q)`.

Lean proposition: `Entry_11_3.entry03` of `Statements`.

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i,
300 terms): residual `< 3e-40`.  Verdict: TRUE.  (Book proof: Heine plus
Slater (50); proof left open.)
-/

namespace RNotes.PartI.Chapter11.Entry_11_3_3

open RNotes.PartI.Chapter11.Entry_11_3

open RNotes
open RNotes.PartII.Chapter01
open scoped Topology

private theorem disk_pow (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem one_sub_ne (q : ℂ) (hq : ‖q‖ < 1) : 1-q ≠ 0 := by
  intro h
  have h' : q = 1 := (sub_eq_zero.mp h).symm
  rw [h', norm_one] at hq
  exact (lt_irrefl _ hq)

private noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-(q^2)) (q^2) n * q^n /
    Upstream.finiteQPoch q q (2*n+1)

private noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

private noncomputable def slaterTerm (q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q^2) m * (-q)^(m^2+2*m) /
    Upstream.finiteQPoch (-q) (-q) (2*m+1)

private noncomputable def slaterSeries (q : ℂ) : ℂ :=
  ∑' m : ℕ, slaterTerm q m

private theorem sourceSeries_eq (q : ℂ) :
    (∑' n : ℕ, poch (-(q^2)) (q^2) n * q^n /
      poch q q (2*n+1)) = sourceSeries q := by
  unfold sourceSeries
  apply tsum_congr
  intro n
  have hp (a b : ℂ) (k : ℕ) :
      poch a b k = Upstream.finiteQPoch a b k :=
    (finiteQPoch_eq_prod_range a b k).symm
  rw [hp, hp, sourceTerm]

/-! ## Confluent Heine transformation without a singular limit -/

/-- Expand the shifted tail of (q^3;q^2)_infinity using Euler, with
the geometric q-binomial coefficient on the other axis. -/
private noncomputable def kernel (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-(q^2)) (q^2) q n *
    Entry_1_4_6.eulerParameterTerm (q^2) (-q) m *
      (q^2)^(n*m)

private theorem kernel_row (q : ℂ) (n m : ℕ) :
    kernel q n m = qBinomialTerm (-(q^2)) (q^2) q n *
      Entry_1_4_6.eulerParameterTerm (q^2) ((-q)*(q^2)^n) m := by
  unfold kernel Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul (q^2) n m] <;> ring

private theorem kernel_col (q : ℂ) (n m : ℕ) :
    kernel q n m = Entry_1_4_6.eulerParameterTerm (q^2) (-q) m *
      qBinomialTerm (-(q^2)) (q^2) (q*(q^2)^m) n := by
  unfold kernel qBinomialTerm
  rw [mul_pow, ← pow_mul (q^2) m n, Nat.mul_comm m n] <;> ring

private theorem kernel_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (kernel q)) := by
  have hQ := disk_pow q hq 2 (by decide)
  have hA := qBinomialSeries_norm_summable (-(q^2)) (q^2) q hQ hq
  have hB := (Entry_1_4_8.eulerParameterSeries_summable (q^2) (-q) hQ).norm
  have hmaj := hA.mul_of_nonneg hB
    (fun n => norm_nonneg (qBinomialTerm (-(q^2)) (q^2) q n))
    (fun m => norm_nonneg (Entry_1_4_6.eulerParameterTerm (q^2) (-q) m))
  apply hmaj.of_norm_bounded
  rintro ⟨n,m⟩
  change ‖kernel q n m‖ ≤
    ‖qBinomialTerm (-(q^2)) (q^2) q n‖ *
      ‖Entry_1_4_6.eulerParameterTerm (q^2) (-q) m‖
  rw [kernel, norm_mul, norm_mul, norm_pow]
  have hp : ‖q^2‖^(n*m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hQ.le
  calc
    _ ≤ (‖qBinomialTerm (-(q^2)) (q^2) q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q^2) (-q) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := mul_one _

private theorem row_tsum (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' m : ℕ, kernel q n m) =
      qBinomialTerm (-(q^2)) (q^2) q n *
        qPochhammerInfinity (q^3*(q^2)^n) (q^2) := by
  have hQ := disk_pow q hq 2 (by decide)
  calc
    _ = ∑' m : ℕ, qBinomialTerm (-(q^2)) (q^2) q n *
        Entry_1_4_6.eulerParameterTerm (q^2) ((-q)*(q^2)^n) m :=
      tsum_congr (kernel_row q n)
    _ = qBinomialTerm (-(q^2)) (q^2) q n *
        Entry_1_4_6.eulerParameterSeries (q^2) ((-q)*(q^2)^n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = _ := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product _ _ hQ,
        show -((-q)*(q^2)^n)*(q^2) = q^3*(q^2)^n by ring]

private theorem row_product (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity q (q^2) * sourceTerm q n =
      ∑' m : ℕ, kernel q n m := by
  have hQ := disk_pow q hq 2 (by decide)
  have h3 := disk_pow q hq 3 (by decide)
  have hD := finiteEulerPochhammer_ne_zero (q^2) hQ n
  have hC := finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2) h3 hQ n
  have hO : qPochhammerInfinity q (q^2) =
      (1-q) * qPochhammerInfinity (q^3) (q^2) := by
    simpa only [show q*q^2=q^3 by ring] using
      qPochhammerInfinity_one_step q (q^2) hQ
  have ht := qPochhammerInfinity_eq_finite_mul_shift (q^3) (q^2) hQ n
  rw [row_tsum q hq n, hO, ht, sourceTerm,
    Entry_1_4_6.finiteEuler_odd_split, qBinomialTerm, qBinomialCoefficient]
  field_simp [one_sub_ne q hq, hD, hC] <;> ring

private theorem col_tsum (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' n : ℕ, kernel q n m) =
      Entry_1_4_6.eulerParameterTerm (q^2) (-q) m *
        (qPochhammerInfinity (-(q^3)*(q^2)^m) (q^2) /
          qPochhammerInfinity (q*(q^2)^m) (q^2)) := by
  have hQ := disk_pow q hq 2 (by decide)
  have hz : ‖q*(q^2)^m‖ < 1 :=
    StandardHeine.norm_mul_pow_lt_one q (q^2) hq hQ m
  calc
    _ = ∑' n : ℕ, Entry_1_4_6.eulerParameterTerm (q^2) (-q) m *
        qBinomialTerm (-(q^2)) (q^2) (q*(q^2)^m) n :=
      tsum_congr (fun n => kernel_col q n m)
    _ = Entry_1_4_6.eulerParameterTerm (q^2) (-q) m *
        qBinomialSeries (-(q^2)) (q^2) (q*(q^2)^m) := by
      rw [qBinomialSeries, tsum_mul_left]
    _ = _ := by
      rw [qBinomialTheorem _ _ _ hQ hz,
        show (-(q^2))*(q*(q^2)^m) = -(q^3)*(q^2)^m by ring]

private theorem euler_weight (q : ℂ) (m : ℕ) :
    (-q)^m * (q^2)^RNotesQseries.triangular m =
      (-q)^(m^2+2*m) := by
  have he : m + 2*RNotesQseries.triangular m = m^2+2*m := by
    nlinarith [RNotesQseries.two_mul_triangular m]
  calc
    _ = (-q)^m * ((-q)^2)^RNotesQseries.triangular m := by
      rw [show (-q)^2 = q^2 by ring]
    _ = (-q)^(m+2*RNotesQseries.triangular m) := by
      rw [← pow_mul (-q) 2 (RNotesQseries.triangular m), ← pow_add]
    _ = _ := by rw [he]

private theorem col_product (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammerInfinity q (q^2) * (∑' n : ℕ, kernel q n m) =
      qPochhammerInfinity (-q) (q^2) * slaterTerm q m := by
  have hQ := disk_pow q hq 2 (by decide)
  have h3 := disk_pow q hq 3 (by decide)
  have hD := finiteEulerPochhammer_ne_zero (q^2) hQ m
  have hC := finiteQPoch_ne_zero_of_norm_lt_one (-(q^3)) (q^2)
    (by simpa only [norm_neg] using h3) hQ m
  have hp : 1+q ≠ 0 := by
    simpa only [sub_neg_eq_add] using one_sub_ne (-q) (by simpa using hq)
  have hz : ‖q*(q^2)^m‖ < 1 :=
    StandardHeine.norm_mul_pow_lt_one q (q^2) hq hQ m
  have htail := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q*(q^2)^m) (q^2) hz hQ
  have hO := qPochhammerInfinity_eq_finite_mul_shift q (q^2) hQ m
  have hNstep : qPochhammerInfinity (-q) (q^2) =
      (1+q)*qPochhammerInfinity (-(q^3)) (q^2) := by
    simpa only [sub_neg_eq_add, show (-q)*(q^2)=-(q^3) by ring] using
      qPochhammerInfinity_one_step (-q) (q^2) hQ
  have hN := qPochhammerInfinity_eq_finite_mul_shift (-(q^3)) (q^2) hQ m
  have hden : Upstream.finiteQPoch (-q) (-q) (2*m+1) =
      (1+q)*Upstream.finiteQPoch (q^2) (q^2) m *
        Upstream.finiteQPoch (-(q^3)) (q^2) m := by
    simpa only [sub_neg_eq_add, show (-q)^2=q^2 by ring,
      show (-q)^3=-(q^3) by ring] using
      Entry_1_4_6.finiteEuler_odd_split (-q) m
  rw [col_tsum q hq m, hO, hNstep, hN, slaterTerm, hden]
  unfold Entry_1_4_6.eulerParameterTerm
  rw [euler_weight]
  field_simp [hp, hD, hC, htail] <;> ring

private theorem heine_specialization (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q^2)^2 * sourceSeries q =
      qPochhammerInfinity (-q) (q^2) * slaterSeries q := by
  have hrows : qPochhammerInfinity q (q^2)*sourceSeries q =
      ∑' n : ℕ, ∑' m : ℕ, kernel q n m := by
    unfold sourceSeries
    rw [← tsum_mul_left]
    exact tsum_congr (row_product q hq)
  have hcomm : (∑' n : ℕ, ∑' m : ℕ, kernel q n m) =
      ∑' m : ℕ, ∑' n : ℕ, kernel q n m :=
    (kernel_summable q hq).tsum_comm.symm
  have hcols : qPochhammerInfinity q (q^2) *
      (∑' m : ℕ, ∑' n : ℕ, kernel q n m) =
      qPochhammerInfinity (-q) (q^2) * slaterSeries q := by
    unfold slaterSeries
    calc
      _ = ∑' m : ℕ, qPochhammerInfinity q (q^2) *
          (∑' n : ℕ, kernel q n m) := by rw [tsum_mul_left]
      _ = ∑' m : ℕ, qPochhammerInfinity (-q) (q^2) * slaterTerm q m :=
        tsum_congr (col_product q hq)
      _ = _ := by rw [tsum_mul_left]
  calc
    _ = qPochhammerInfinity q (q^2) *
        (qPochhammerInfinity q (q^2)*sourceSeries q) := by ring
    _ = qPochhammerInfinity q (q^2) *
        (∑' n : ℕ, ∑' m : ℕ, kernel q n m) := by rw [hrows]
    _ = _ := by rw [hcomm, hcols]

/-! ## Slater (50) is the already-proved Part II Entry 3.4.4 -/

private theorem slater_series_bridge (q : ℂ) :
    RNotes.PartII.Chapter03.Entry_3_4_4.leftSeries (-q) =
      (-q)*slaterSeries q := by
  unfold RNotes.PartII.Chapter03.Entry_3_4_4.leftSeries slaterSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  unfold RNotes.PartII.Chapter03.Entry_3_4_4.term slaterTerm
  rw [neg_neg, show (-q)^2=q^2 by ring,
    show (m+1)^2=m^2+2*m+1 by ring, pow_succ] <;> ring

private theorem slater_evaluation (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    slaterSeries q = Entry_1_6_6.psi (q^6) / Entry_1_6_6.psi q := by
  have hn : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have h := RNotes.PartII.Chapter03.Entry_3_4_4.statement_of_chapterDomain
    (q := -q) hn
  unfold RNotes.PartII.Chapter03.Entry_3_4_4.statement at h
  rw [slater_series_bridge, show (-q)^6=q^6 by ring, neg_neg] at h
  apply mul_left_cancel₀ (neg_ne_zero.mpr hq0)
  calc
    (-q)*slaterSeries q = (-q)*Entry_1_6_6.psi (q^6)/Entry_1_6_6.psi q := h
    _ = _ := by ring

/-! ## Exact product normalization -/

private theorem psi_mul_odd (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_1_6_6.psi q * qPochhammerInfinity (q^2) (q^4) =
      qPochhammerInfinity (-q) (q^2) * qPochhammerInfinity (q^2) (q^2) := by
  have hQ := disk_pow q hq 2 (by decide)
  have hs := qPochhammerInfinity_even_odd (-q) q hq
  rw [show (-q)*q=-(q^2) by ring] at hs
  have hr := Entry_1_5_3.reciprocalProduct (q^2) hQ
  rw [show (q^2)^2=q^4 by ring] at hr
  rw [Entry_1_6_6.psi_eq_gaussProduct q hq, hs]
  calc
    _ = (qPochhammerInfinity (-q) (q^2) *
          qPochhammerInfinity (q^2) (q^2)) *
        (qPochhammerInfinity (-(q^2)) (q^2) *
          qPochhammerInfinity (q^2) (q^4)) := by ring
    _ = _ := by rw [hr, mul_one]

private theorem odd_mul_psi_six (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (q^2) (q^4) * Entry_1_6_6.psi (q^6) =
      H6 (q^2) := by
  have h4 := disk_pow q hq 4 (by decide)
  have h6 := disk_pow q hq 6 (by decide)
  have hs := RNotes.PartI.Chapter11.Entry_11_3_1.qPochhammerInfinity_residue_three
    (q^2) (q^4) h4
  rw [show (q^4)^3=q^12 by ring, show q^2*q^4=q^6 by ring,
    show q^2*(q^4)^2=q^10 by ring] at hs
  have hr := Entry_1_5_3.reciprocalProduct (q^6) h6
  rw [show (q^6)^2=q^12 by ring] at hr
  rw [hs, Entry_1_6_6.psi_eq_gaussProduct (q^6) h6,
    show (q^6)^2=q^12 by ring]
  calc
    _ = (qPochhammerInfinity (q^2) (q^12) *
          qPochhammerInfinity (q^10) (q^12) *
          qPochhammerInfinity (q^12) (q^12)) *
        (qPochhammerInfinity (-(q^6)) (q^6) *
          qPochhammerInfinity (q^6) (q^12)) := by ring
    _ = _ := by
      rw [hr, mul_one]
      simp only [H6, show (q^2)^6=q^12 by ring, show (q^2)^5=q^10 by ring]

private theorem slater_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (qPochhammerInfinity (-q) (q^2)*qPochhammerInfinity (q^2) (q^2)) *
      slaterSeries q = H6 (q^2) := by
  have hp := RNotes.PartII.Chapter03.Entry_3_4_4.psi_ne_zero_of_norm_lt_one344 q hq
  calc
    _ = (Entry_1_6_6.psi q * qPochhammerInfinity (q^2) (q^4)) *
        (Entry_1_6_6.psi (q^6)/Entry_1_6_6.psi q) := by
      rw [psi_mul_odd q hq, slater_evaluation q hq hq0]
    _ = qPochhammerInfinity (q^2) (q^4)*Entry_1_6_6.psi (q^6) := by
      field_simp [hp] <;> ring
    _ = _ := odd_mul_psi_six q hq

private theorem phi_eq_theta_nonzero (x : ℂ) (hx : x ≠ 0) :
    phi x = ramanujanTheta x x := by
  unfold phi ramanujanTheta
  apply tsum_congr
  intro n
  rw [thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
    div_self hx, one_zpow, one_mul]

private theorem phi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi (-q) = qPochhammerInfinity q (q^2)^2 *
      qPochhammerInfinity (q^2) (q^2) := by
  have hn : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hQ := disk_pow q hq 2 (by decide)
  have hprod : ‖(-q)*(-q)‖ < 1 := by
    rw [show (-q)*(-q)=q^2 by ring]
    exact hQ
  rw [phi_eq_theta_nonzero (-q) hn,
    ramanujanTheta_eq_thetaProduct (-q) (-q) hn hn hprod]
  simp only [ramanujanThetaProduct, neg_neg, show (-q)*(-q)=q^2 by ring] <;> ring

private theorem phi_zero : phi 0 = 1 := by
  unfold phi
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    exact zero_zpow _ (pow_ne_zero 2 hn)

private theorem sourceSeries_zero : sourceSeries 0 = 1 := by
  unfold sourceSeries
  rw [tsum_eq_single 0]
  · simp [sourceTerm]
  · intro n hn
    rw [sourceTerm, zero_pow hn, mul_zero, zero_div]

/-- (11.3.6). -/
theorem entry_11_3_3 (q : ℂ) : entry03 q := by
  unfold entry03
  intro hq
  change ‖q‖ < 1 at hq
  rw [sourceSeries_eq q]
  by_cases hq0 : q = 0
  · subst q
    rw [sourceSeries_zero, neg_zero, phi_zero]
    simp [H6, qPochhammerInfinity, qPochhammerFactor]
  · have hQ := disk_pow q hq 2 (by decide)
    have hO := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hQ
    have hE := eulerPochhammerInfinity_ne_zero (q^2) hQ
    have hphi := phi_product q hq hq0
    have hphi0 : phi (-q) ≠ 0 := by
      rw [hphi]
      exact mul_ne_zero (pow_ne_zero 2 hO) hE
    apply (eq_div_iff hphi0).2
    calc
      sourceSeries q * phi (-q) =
          (qPochhammerInfinity q (q^2)^2 * sourceSeries q) *
            qPochhammerInfinity (q^2) (q^2) := by
        rw [hphi]
        ring
      _ = (qPochhammerInfinity (-q) (q^2) * slaterSeries q) *
            qPochhammerInfinity (q^2) (q^2) := by
        rw [heine_specialization q hq]
      _ = (qPochhammerInfinity (-q) (q^2) *
            qPochhammerInfinity (q^2) (q^2)) * slaterSeries q := by ring
      _ = H6 (q^2) := slater_product q hq hq0

end RNotes.PartI.Chapter11.Entry_11_3_3


