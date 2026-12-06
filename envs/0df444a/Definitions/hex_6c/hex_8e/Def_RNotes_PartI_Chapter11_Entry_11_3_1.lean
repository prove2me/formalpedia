-- Prove2me | Definitions.hex_6c.hex_8e.Def_RNotes_PartI_Chapter11_Entry_11_3_1
-- name    : RNotes_PartI_Chapter11_Entry_11_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:57:05.039915+00:00
-- url     : https://prove2.me/theorems/6c8e2136-370b-5789-b4c3-38521d9c6d50
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_1 of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_96.hex_fa.Def_RNotes_PartII_Chapter03_Entry_3_4_1_SpecialValue
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.3.1

Andrews--Berndt, printed p. 254, one-based PDF p. 258 (lost notebook pp. 6, 16).
`G₆(q) := (q^3;q^6)_∞^2 (q^6;q^6)_∞` is (11.3.1), printed p. 253 / PDF p. 257
(Lean: `RNotes.PartI.Chapter11.G6`).

Transcription, `|q| < 1`:

  (11.3.4)  `∑_{n≥0} (-q;q^2)_n q^{n^2} / (q;q)_{2n} = G₆(q^2) / (q;q)_∞`.

Lean proposition: `Entry_11_3.entry01` of `Statements`.

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i):
residual `< 2e-40`.  Verdict: TRUE.  (Slater (29).)

Proof (ChatGPT Q8919): specialize the proved Part II Entry 3.4.1 Bailey limit at a = 1.
The second unilateral series vanishes. Jacobi's product formula and
residue-three splitting give exactly the G6 product in Statements.lean.

Direct repository lemmas used below:

* RNotes.PartII.Chapter03.Entry_3_4_1.baileyLimitStatement_one
* RNotes.PartII.Chapter03.Entry_3_4_1.baileyThetaSeries_eq_thetaCombination
* RNotes.PartII.Chapter03.Entry_3_4_1.firstSeries_zero
* RNotes.PartII.Chapter01.Entry_1_5_3.reciprocalProduct
* RNotes.ramanujanTheta_eq_thetaProduct
* RNotes.qPochhammerInfinity_mul_neg
* RNotes.qPochhammerInfinity_even_odd
* RNotes.qPochhammerInfinity_one_step
* RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
* RNotes.eulerPochhammerInfinity_ne_zero
* RNotes.finiteQPoch_ne_zero_of_norm_lt_one
* RNotes.tendsto_finiteQPoch_atTop
* RNotes.finiteQPoch_eq_prod_range
* RNotes.finiteQPoch_add_two
* RNotes.finiteQPoch_succ_head
* RNotes.Upstream.finiteQPoch_succ
* RNotes.Upstream.finiteQPoch_zero
-/

namespace RNotes.PartI.Chapter11.Entry_11_3_1

open RNotes Filter
open RNotes.PartII.Chapter03.Entry_3_4_1
open scoped BigOperators Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## Finite products and residue-three splitting -/

theorem norm_pow_lt_one_of_disk (t : ℂ) (ht : ‖t‖ < 1)
    (m : ℕ) (hm : m ≠ 0) : ‖t ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg t) ht hm

theorem poch_eq_finiteQPoch (a q : ℂ) (n : ℕ) :
    poch a q n = Upstream.finiteQPoch a q n :=
  (finiteQPoch_eq_prod_range a q n).symm

theorem finiteQPoch_residue_three (a t : ℂ) (n : ℕ) :
    Upstream.finiteQPoch a t (3 * n) =
      Upstream.finiteQPoch a (t ^ 3) n *
        Upstream.finiteQPoch (a * t) (t ^ 3) n *
        Upstream.finiteQPoch (a * t ^ 2) (t ^ 3) n := by
  induction n with
  | zero =>
      simp only [Nat.mul_zero, Upstream.finiteQPoch_zero, one_mul]
  | succ n ih =>
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega,
        Upstream.finiteQPoch_succ, finiteQPoch_add_two, ih,
        Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ,
        Upstream.finiteQPoch_succ]
      simp only [pow_add, pow_mul, pow_one]
      ring

theorem qPochhammerInfinity_residue_three
    (a t : ℂ) (ht : ‖t‖ < 1) :
    qPochhammerInfinity a t =
      qPochhammerInfinity a (t ^ 3) *
        qPochhammerInfinity (a * t) (t ^ 3) *
        qPochhammerInfinity (a * t ^ 2) (t ^ 3) := by
  have ht3 := norm_pow_lt_one_of_disk t ht 3 (by norm_num)
  have hsub : Tendsto (fun n : ℕ => 3 * n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hl := (tendsto_finiteQPoch_atTop a t ht).comp hsub
  have hr :=
    ((tendsto_finiteQPoch_atTop a (t ^ 3) ht3).mul
      (tendsto_finiteQPoch_atTop (a * t) (t ^ 3) ht3)).mul
        (tendsto_finiteQPoch_atTop (a * t ^ 2) (t ^ 3) ht3)
  have hl' : Tendsto
      (fun n : ℕ =>
        Upstream.finiteQPoch a (t ^ 3) n *
          Upstream.finiteQPoch (a * t) (t ^ 3) n *
          Upstream.finiteQPoch (a * t ^ 2) (t ^ 3) n)
      atTop (𝓝 (qPochhammerInfinity a t)) := by
    refine hl.congr (fun n => ?_)
    simp only [Function.comp_apply, finiteQPoch_residue_three]
  exact tendsto_nhds_unique hl' hr

/-! ## The cubic theta product -/

def cubicProduct (t : ℂ) : ℂ :=
  qPochhammerInfinity (-t) (t ^ 3) *
    qPochhammerInfinity (-(t ^ 2)) (t ^ 3) *
    qPochhammerInfinity (t ^ 3) (t ^ 3)

/-- Both orders of the theta parameters have the same product. -/
theorem cubic_theta_products (t : ℂ) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    ramanujanTheta t (t ^ 2) = cubicProduct t ∧
      ramanujanTheta (t ^ 2) t = cubicProduct t := by
  have ht3 := norm_pow_lt_one_of_disk t ht 3 (by norm_num)
  have h12 : t * t ^ 2 = t ^ 3 := by ring
  have h21 : t ^ 2 * t = t ^ 3 := by ring
  constructor
  · simpa only [ramanujanThetaProduct, h12, cubicProduct] using
      (ramanujanTheta_eq_thetaProduct t (t ^ 2)
        ht0 (pow_ne_zero 2 ht0) (by rw [h12]; exact ht3))
  · calc
      ramanujanTheta (t ^ 2) t =
          ramanujanThetaProduct (t ^ 2) t :=
        ramanujanTheta_eq_thetaProduct (t ^ 2) t
          (pow_ne_zero 2 ht0) ht0 (by rw [h21]; exact ht3)
      _ = cubicProduct t := by
        unfold ramanujanThetaProduct cubicProduct
        rw [h21]
        ring

/-- The elementary normalization `(t;t²)∞ f(t,t²) = G6(t)`. -/
theorem cubicProduct_normalization (t : ℂ) (ht : ‖t‖ < 1) :
    qPochhammerInfinity t (t ^ 2) * cubicProduct t = G6 t := by
  have ht3 := norm_pow_lt_one_of_disk t ht 3 (by norm_num)
  have hC : qPochhammerInfinity (-(t ^ 3)) (t ^ 3) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(t ^ 3)) (t ^ 3) (by simpa only [norm_neg] using ht3) ht3
  have htriple :
      qPochhammerInfinity (-t) t =
        qPochhammerInfinity (-t) (t ^ 3) *
          qPochhammerInfinity (-(t ^ 2)) (t ^ 3) *
          qPochhammerInfinity (-(t ^ 3)) (t ^ 3) := by
    simpa only [show (-t) * t = -(t ^ 2) by ring,
      show (-t) * t ^ 2 = -(t ^ 3) by ring] using
      qPochhammerInfinity_residue_three (-t) t ht
  have hrec := PartII.Chapter01.Entry_1_5_3.reciprocalProduct t ht
  have hrec3 :
      qPochhammerInfinity (-(t ^ 3)) (t ^ 3) *
        qPochhammerInfinity (t ^ 3) (t ^ 6) = 1 := by
    simpa only [show (t ^ 3) ^ 2 = t ^ 6 by ring] using
      PartII.Chapter01.Entry_1_5_3.reciprocalProduct (t ^ 3) ht3
  have hcancel :
      qPochhammerInfinity t (t ^ 2) *
          (qPochhammerInfinity (-t) (t ^ 3) *
            qPochhammerInfinity (-(t ^ 2)) (t ^ 3)) =
        qPochhammerInfinity (t ^ 3) (t ^ 6) := by
    apply mul_right_cancel₀ hC
    calc
      (qPochhammerInfinity t (t ^ 2) *
          (qPochhammerInfinity (-t) (t ^ 3) *
            qPochhammerInfinity (-(t ^ 2)) (t ^ 3))) *
          qPochhammerInfinity (-(t ^ 3)) (t ^ 3) =
        qPochhammerInfinity (-t) t *
          qPochhammerInfinity t (t ^ 2) := by
            rw [htriple]
            ring
      _ = 1 := hrec
      _ = qPochhammerInfinity (t ^ 3) (t ^ 6) *
          qPochhammerInfinity (-(t ^ 3)) (t ^ 3) := by
            simpa only [mul_comm] using hrec3.symm
  have hsplit :
      qPochhammerInfinity (t ^ 3) (t ^ 3) =
        qPochhammerInfinity (t ^ 3) (t ^ 6) *
          qPochhammerInfinity (t ^ 6) (t ^ 6) := by
    have h := qPochhammerInfinity_even_odd (t ^ 3) (t ^ 3) ht3
    rw [show t ^ 3 * t ^ 3 = t ^ 6 by ring,
      show (t ^ 3) ^ 2 = t ^ 6 by ring] at h
    exact h
  unfold cubicProduct G6
  calc
    qPochhammerInfinity t (t ^ 2) *
        (qPochhammerInfinity (-t) (t ^ 3) *
          qPochhammerInfinity (-(t ^ 2)) (t ^ 3) *
          qPochhammerInfinity (t ^ 3) (t ^ 3)) =
      (qPochhammerInfinity t (t ^ 2) *
        (qPochhammerInfinity (-t) (t ^ 3) *
          qPochhammerInfinity (-(t ^ 2)) (t ^ 3))) *
        qPochhammerInfinity (t ^ 3) (t ^ 3) := by ring
    _ = qPochhammerInfinity (t ^ 3) (t ^ 6) *
        (qPochhammerInfinity (t ^ 3) (t ^ 6) *
          qPochhammerInfinity (t ^ 6) (t ^ 6)) := by
      rw [hcancel, hsplit]
    _ = _ := by ring

/-! ## Deriving all regularity conditions at a = 1 -/

theorem minus_one_qPochhammer_ne_zero (t : ℂ) (ht : ‖t‖ < 1) :
    qPochhammerInfinity (-1) t ≠ 0 := by
  have htail : qPochhammerInfinity (-t) t ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-t) t (by simpa only [norm_neg] using ht) ht
  have hstep : qPochhammerInfinity (-1) t =
      2 * qPochhammerInfinity (-t) t := by
    have h := qPochhammerInfinity_one_step (-1 : ℂ) t ht
    rw [h]
    norm_num
  rw [hstep]
  exact mul_ne_zero (by norm_num) htail

theorem theta_one_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ramanujanTheta 1 (q ^ 2) ≠ 0 := by
  have hq2 := norm_pow_lt_one_of_disk q hq 2 (by norm_num)
  have heq := ramanujanTheta_eq_thetaProduct (1 : ℂ) (q ^ 2)
    (by norm_num) (pow_ne_zero 2 hq0) (by simpa only [one_mul] using hq2)
  rw [heq]
  simp only [ramanujanThetaProduct, one_mul]
  exact mul_ne_zero
    (mul_ne_zero (minus_one_qPochhammer_ne_zero (q ^ 2) hq2)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-(q ^ 2)) (q ^ 2) (by simpa only [norm_neg] using hq2) hq2))
    (eulerPochhammerInfinity_ne_zero (q ^ 2) hq2)

theorem denominatorAdmissible_one (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : DenominatorAdmissible 1 q := by
  have hq2 := norm_pow_lt_one_of_disk q hq 2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [one_mul] using
      finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n)
  · intro n
    simpa only [div_one] using
      finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
        (by simpa only [norm_neg] using hq) hq2 n
  · simpa only [one_mul] using eulerPochhammerInfinity_ne_zero q hq
  · simpa only [div_one] using
      qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2)
        (by simpa only [norm_neg] using hq) hq2
  · simpa only [div_one] using theta_one_ne_zero q hq hq0

theorem baileyProductAdmissible_one (q : ℂ) (hq : ‖q‖ < 1) :
    BaileyProductAdmissible 1 q := by
  have hq2 := norm_pow_lt_one_of_disk q hq 2 (by norm_num)
  have hO := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hE := eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  have hN := qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2)
    (by simpa only [norm_neg] using hq) hq2
  have hM := qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q ^ 2)) (q ^ 2)
    (by simpa only [norm_neg] using hq2) hq2
  unfold BaileyProductAdmissible
  simp only [div_one, one_pow, one_mul, neg_one_mul]
  exact ⟨hO, hE, hN, hE, hE, hO, by norm_num,
    minus_one_qPochhammer_ne_zero (q ^ 2) hq2, hM⟩

/-! ## The two unilateral series at a = 1 -/

theorem finiteQPoch_one_succ (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (1 : ℂ) q (n + 1) = 0 := by
  simpa only [sub_self, zero_mul] using
    finiteQPoch_succ_head (1 : ℂ) q n

theorem secondSeries_one_eq_zero (q : ℂ) : secondSeries 1 q = 0 := by
  have hz (n : ℕ) : secondTerm 1 q n = 0 := by
    simp only [secondTerm, div_one,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      finiteQPoch_one_succ, zero_div, zero_mul]
  simp only [secondSeries, hz, tsum_zero]

theorem sourceSeries_eq_firstSeries (q : ℂ) :
    (∑' n : ℕ, poch (-q) (q ^ 2) n * q ^ (n ^ 2) /
      poch q q (2 * n)) = firstSeries 1 q := by
  unfold firstSeries
  apply tsum_congr
  intro n
  simp only [poch_eq_finiteQPoch, firstTerm, neg_one_mul,
    one_mul, one_pow, mul_one]
  ring

theorem baileyPrefactor_one_eq (q : ℂ) (hq : ‖q‖ < 1) :
    baileyPrefactor 1 q =
      qPochhammerInfinity (-q) (q ^ 2) /
        (2 * qPochhammerInfinity (q ^ 2) (q ^ 2)) := by
  have hq2 := norm_pow_lt_one_of_disk q hq 2 (by norm_num)
  have hO := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hE := eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  unfold baileyPrefactor
  simp only [div_one, one_pow, one_mul, neg_one_mul]
  field_simp [hO, hE] <;> ring

theorem thetaCombination_one_eq (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaCombination 1 q = 2 * cubicProduct (q ^ 2) := by
  have ht := cubic_theta_products (q ^ 2)
    (norm_pow_lt_one_of_disk q hq 2 (by norm_num)) (pow_ne_zero 2 hq0)
  unfold thetaCombination
  simp only [one_pow, inv_one, one_mul]
  rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ht.1, ht.2]
  ring

/-- The complete nonzero-base specialization of the existing Bailey limit. -/
theorem firstSeries_one_evaluation (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    firstSeries 1 q =
      qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) * cubicProduct (q ^ 2) := by
  have hsource : sourceDomain 1 q := ⟨hq, by norm_num⟩
  have hcore := baileyLimitStatement_one hq hq0
    (denominatorAdmissible_one q hq hq0) (baileyProductAdmissible_one q hq)
  change firstSeries 1 q + secondSeries 1 q =
    baileyPrefactor 1 q * baileyThetaSeries 1 q at hcore
  rw [secondSeries_one_eq_zero, add_zero,
    baileyThetaSeries_eq_thetaCombination hsource,
    thetaCombination_one_eq q hq hq0, baileyPrefactor_one_eq q hq] at hcore
  have hE := eulerPochhammerInfinity_ne_zero (q ^ 2)
    (norm_pow_lt_one_of_disk q hq 2 (by norm_num))
  calc
    firstSeries 1 q =
        (qPochhammerInfinity (-q) (q ^ 2) /
          (2 * qPochhammerInfinity (q ^ 2) (q ^ 2))) *
          (2 * cubicProduct (q ^ 2)) := hcore
    _ = _ := by field_simp [hE] <;> ring

/-! ## The literal Chapter 11 theorem -/

theorem entry_11_3_1 (q : ℂ) : Entry_11_3.entry01 q := by
  unfold Entry_11_3.entry01
  intro hq
  change ‖q‖ < 1 at hq
  rw [sourceSeries_eq_firstSeries q]
  by_cases hq0 : q = 0
  · subst q
    rw [firstSeries_zero]
    simp [G6, qPochhammerInfinity, qPochhammerFactor]
  · have hq2 := norm_pow_lt_one_of_disk q hq 2 (by norm_num)
    have hE2 := eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
    have hsplit : qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      simpa only [show q * q = q ^ 2 by ring] using
        qPochhammerInfinity_even_odd q q hq
    rw [firstSeries_one_evaluation q hq hq0]
    apply (eq_div_iff (eulerPochhammerInfinity_ne_zero q hq)).mpr
    calc
      (qPochhammerInfinity (-q) (q ^ 2) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) * cubicProduct (q ^ 2)) *
          qPochhammerInfinity q q =
        (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2)) * cubicProduct (q ^ 2) := by
            rw [hsplit]
            field_simp [hE2] <;> ring
      _ = qPochhammerInfinity (q ^ 2) ((q ^ 2) ^ 2) *
          cubicProduct (q ^ 2) := by
        rw [qPochhammerInfinity_mul_neg q (q ^ 2) hq2]
      _ = G6 (q ^ 2) := cubicProduct_normalization (q ^ 2) hq2

end


end RNotes.PartI.Chapter11.Entry_11_3_1


