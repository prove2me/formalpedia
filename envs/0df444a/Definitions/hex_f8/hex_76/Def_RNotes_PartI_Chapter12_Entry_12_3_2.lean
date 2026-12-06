-- Prove2me | Definitions.hex_f8.hex_76.Def_RNotes_PartI_Chapter12_Entry_12_3_2
-- name    : RNotes_PartI_Chapter12_Entry_12_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:40:55.944132+00:00
-- url     : https://prove2.me/theorems/f876705e-92e3-52f2-991a-3db3da8a98cd
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_2
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_2 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_6f.hex_e9.Def_RNotes_PartII_Chapter03_Entry_3_3_5
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.2 (lost notebook p. 8)

Printed page 265, one-based PDF page 268, display (12.3.2).

Verbatim: *Recall that Ramanujan's theta function `φ(q)` is defined by (1.1.6)
in Chapter 1. Then*
```text
 ∑_{n=0}^{∞} (-1)^n (q;q^2)_n q^{n^2} / ((-a;q^2)_{n+1} (-q^2/a;q^2)_n)
  - (1+1/a) ∑_{n=0}^{∞} (-1)^n (q;q^2)_n q^{(n+1)^2} / ((-aq;q^2)_{n+1} (-q/a;q^2)_{n+1})
   = (q;q^2)_∞ φ(-q) / ((-a;q)_∞ (-q/a;q)_∞).
```
Implicit hypotheses made explicit: `|q| < 1`, `q ≠ 0`, `a ≠ 0`, and
`-a ∉ {q^k : k ∈ ℤ}` (exactly the condition that no denominator vanishes).

Numerical check (mpmath, 40 digits, 3 complex points): residuals `< 2e-40`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_2

open RNotes RNotes.PartI.Chapter12.PF

/-- Domain of (12.3.2). -/
def Domain (q a : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)

open Filter
open scoped Topology
open RNotes.PartII.Chapter06.ClearedSeed637

private theorem squareDisk (q : ℂ) (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem sq_ge (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
      have h := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
      simpa [pow_two] using h

private theorem choose_square (n : ℕ) : 2 * Nat.choose n 2 + n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs : Nat.choose (Nat.succ n) 2 = Nat.choose n 2 + n := by
        simpa [Nat.succ_eq_add_one] using choose_two_succ n
      rw [hs]
      calc
        2 * (Nat.choose n 2 + n) + (n + 1) =
            (2 * Nat.choose n 2 + n) + (2 * n + 1) := by omega
        _ = n ^ 2 + (2 * n + 1) := by rw [ih]
        _ = (n + 1) ^ 2 := by ring

private noncomputable def weight (q : ℂ) (e : ℕ → ℕ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ (e n)

private noncomputable def quotSeries (q u v : ℂ) (e : ℕ → ℕ) (i : ℕ) : ℂ :=
  ∑' n : ℕ, weight q e n /
    (poch u (q ^ 2) (n + i) * poch v (q ^ 2) (n + i))

private noncomputable def tailTerm (q u v : ℂ) (e : ℕ → ℕ) (i n : ℕ) : ℂ :=
  weight q e n * pinf (u * (q ^ 2) ^ (n + i)) (q ^ 2) *
    pinf (v * (q ^ 2) ^ (n + i)) (q ^ 2)

private noncomputable def tailSeries (q u v : ℂ) (e : ℕ → ℕ) (i : ℕ) : ℂ :=
  ∑' n : ℕ, tailTerm q u v e i n

private theorem tail_eq (q u v : ℂ) (e : ℕ → ℕ) (i : ℕ)
    (hq : ‖q‖ < 1)
    (hu : ∀ n : ℕ, poch u (q ^ 2) n ≠ 0)
    (hv : ∀ n : ℕ, poch v (q ^ 2) n ≠ 0) :
    pinf u (q ^ 2) * pinf v (q ^ 2) * quotSeries q u v e i =
      tailSeries q u v e i := by
  unfold quotSeries tailSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold tailTerm
  simp only [pinf, poch] at hu hv ⊢
  rw [qPochhammerInfinity_eq_finite_mul_shift u (q ^ 2) (squareDisk q hq) (n + i),
    qPochhammerInfinity_eq_finite_mul_shift v (q ^ 2) (squareDisk q hq) (n + i)]
  field_simp [hu (n + i), hv (n + i)] <;> ring

private theorem tailSeries_diff (q : ℂ) (hq : ‖q‖ < 1)
    (e : ℕ → ℕ) (he : ∀ n, n ≤ e n) (i : ℕ)
    (A B : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U) :
    DifferentiableOn ℂ (fun w => tailSeries q (A w) (B w) e i) U := by
  intro x hx
  have hQ := squareDisk q hq
  have hAx := hA.differentiableAt (hU.mem_nhds hx)
  have hBx := hB.differentiableAt (hU.mem_nhds hx)
  let G : ℂ → ℝ := fun w => ‖A w‖ + ‖B w‖
  let M : ℝ := G x + 1
  have hM : 0 ≤ M := by dsimp [M, G]; positivity
  have hMq : ‖q‖ ≤ M := by
    dsimp [M, G]
    linarith [norm_nonneg (A x), norm_nonneg (B x)]
  have hGc : ContinuousAt G x := hAx.continuousAt.norm.add hBx.continuousAt.norm
  have hlt : G x < M := by dsimp [M]; linarith
  have hnear : ∀ᶠ w in 𝓝 x, G w < M :=
    hGc.tendsto.eventually (isOpen_Iio.mem_nhds hlt)
  have hnbhd : U ∩ {w | G w < M} ∈ 𝓝 x := inter_mem (hU.mem_nhds hx) hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  obtain ⟨K, hK, hbound⟩ := finite_and_infinite_pochhammer_uniform_bound637
    (q ^ 2) hQ M hM
  have hsum : Summable (fun n : ℕ => K ^ 3 * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hterms (n : ℕ) : DifferentiableOn ℂ
      (fun w => tailTerm q (A w) (B w) e i n) (Metric.ball x δ) := by
    intro w hw
    have hwU := (hball hw).1
    have h1 := (hA.differentiableAt (hU.mem_nhds hwU)).mul_const ((q ^ 2) ^ (n + i))
    have h2 := (hB.differentiableAt (hU.mem_nhds hwU)).mul_const ((q ^ 2) ^ (n + i))
    have h3 := (poch_differentiable637 (q ^ 2) hQ
      (A w * (q ^ 2) ^ (n + i))).comp w h1
    have h4 := (poch_differentiable637 (q ^ 2) hQ
      (B w * (q ^ 2) ^ (n + i))).comp w h2
    exact ((h3.const_mul (weight q e n)).mul h4).differentiableWithinAt
  have hmajor (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball x δ) :
      ‖tailTerm q (A w) (B w) e i n‖ ≤ K ^ 3 * ‖q‖ ^ n := by
    have hwM : ‖A w‖ + ‖B w‖ < M := (hball hw).2
    have hMA : ‖A w‖ ≤ M := by linarith [norm_nonneg (B w)]
    have hMB : ‖B w‖ ≤ M := by linarith [norm_nonneg (A w)]
    have hshift (z : ℂ) (hz : ‖z‖ ≤ M) (m : ℕ) :
        ‖z * (q ^ 2) ^ m‖ ≤ M := by
      rw [norm_mul, norm_pow]
      calc
        ‖z‖ * ‖q ^ 2‖ ^ m ≤ M * 1 :=
          mul_le_mul hz (pow_le_one₀ (norm_nonneg _) hQ.le)
            (pow_nonneg (norm_nonneg _) _) hM
        _ = M := mul_one M
    have h1 := (hbound q hMq).1 n
    have h2 := (hbound _ (hshift _ hMA (n + i))).2
    have h3 := (hbound _ (hshift _ hMB (n + i))).2
    have h4 : ‖q‖ ^ (e n) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
    calc
      ‖tailTerm q (A w) (B w) e i n‖ =
          ‖poch q (q ^ 2) n‖ * ‖q‖ ^ (e n) *
            ‖pinf (A w * (q ^ 2) ^ (n + i)) (q ^ 2)‖ *
            ‖pinf (B w * (q ^ 2) ^ (n + i)) (q ^ 2)‖ := by
        simp [tailTerm, weight, norm_mul, norm_pow]
      _ ≤ K * ‖q‖ ^ n * K * K := by gcongr
      _ = K ^ 3 * ‖q‖ ^ n := by ring
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    hsum hterms Metric.isOpen_ball hmajor
  exact (hd.differentiableAt (Metric.ball_mem_nhds x hδ)).differentiableWithinAt

private noncomputable def eProd (q a : ℂ) : ℂ :=
  pinf (-(a * q ^ 2)) (q ^ 2) * pinf (-(q ^ 2 / a)) (q ^ 2)

private noncomputable def oProd (q a : ℂ) : ℂ :=
  pinf (-(a * q)) (q ^ 2) * pinf (-(q / a)) (q ^ 2)

private noncomputable def evenSeries (q a : ℂ) : ℂ :=
  quotSeries q (-(a * q ^ 2)) (-(q ^ 2 / a)) (fun n => n ^ 2) 0

private noncomputable def oddSeries (q a : ℂ) : ℂ :=
  quotSeries q (-(a * q)) (-(q / a)) (fun n => (n + 1) ^ 2) 1

private noncomputable def clearedDifference (q a : ℂ) : ℂ :=
  oProd q a * tailSeries q (-(a * q ^ 2)) (-(q ^ 2 / a)) (fun n => n ^ 2) 0 -
    (1 + a⁻¹) * (1 + a) * eProd q a *
      tailSeries q (-(a * q)) (-(q / a)) (fun n => (n + 1) ^ 2) 1 -
    pinf q (q ^ 2) ^ 3 * pinf (q ^ 2) (q ^ 2)

private theorem cleared_eq (q a : ℂ) (hq : ‖q‖ < 1)
    (he1 : ∀ n : ℕ, poch (-(a * q ^ 2)) (q ^ 2) n ≠ 0)
    (he2 : ∀ n : ℕ, poch (-(q ^ 2 / a)) (q ^ 2) n ≠ 0)
    (ho1 : ∀ n : ℕ, poch (-(a * q)) (q ^ 2) n ≠ 0)
    (ho2 : ∀ n : ℕ, poch (-(q / a)) (q ^ 2) n ≠ 0) :
    clearedDifference q a =
      (eProd q a * oProd q a) *
        (evenSeries q a - (1 + a⁻¹) * (1 + a) * oddSeries q a) -
      pinf q (q ^ 2) ^ 3 * pinf (q ^ 2) (q ^ 2) := by
  unfold clearedDifference
  have he := tail_eq q (-(a * q ^ 2)) (-(q ^ 2 / a)) (fun n => n ^ 2) 0 hq he1 he2
  have ho := tail_eq q (-(a * q)) (-(q / a)) (fun n => (n + 1) ^ 2) 1 hq ho1 ho2
  change eProd q a * evenSeries q a = _ at he
  change oProd q a * oddSeries q a = _ at ho
  rw [← he, ← ho]
  ring

private theorem cleared_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (clearedDifference q) ({0}ᶜ : Set ℂ) := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hQ := squareDisk q hq
  have hP (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F U) :
      DifferentiableOn ℂ (fun w => pinf (F w) (q ^ 2)) U := by
    intro w hw
    exact ((poch_differentiable637 (q ^ 2) hQ (F w)).comp w
      (hF.differentiableAt (hU.mem_nhds hw))).differentiableWithinAt
  have ha (z : ℂ) : DifferentiableOn ℂ (fun w : ℂ => -(w * z)) U :=
    (differentiableOn_id.mul_const z).neg
  have hb (z : ℂ) : DifferentiableOn ℂ (fun w : ℂ => -(z / w)) U :=
    ((differentiableOn_const (c := z)).div differentiableOn_id
      (fun _ hw => hw)).neg
  have hi : DifferentiableOn ℂ (fun w : ℂ => w⁻¹) U := by
    intro w hw
    exact (hasDerivAt_inv (show w ≠ 0 from hw)).differentiableAt.differentiableWithinAt
  have hE : DifferentiableOn ℂ (eProd q) U :=
    (hP _ (ha (q ^ 2))).mul (hP _ (hb (q ^ 2)))
  have hO : DifferentiableOn ℂ (oProd q) U :=
    (hP _ (ha q)).mul (hP _ (hb q))
  have h0 := tailSeries_diff q hq (fun n => n ^ 2) sq_ge 0
    (fun w => -(w * q ^ 2)) (fun w => -(q ^ 2 / w)) U hU
      (ha (q ^ 2)) (hb (q ^ 2))
  have h1 := tailSeries_diff q hq (fun n => (n + 1) ^ 2)
    (fun n => (Nat.le_succ n).trans (sq_ge (n + 1))) 1
    (fun w => -(w * q)) (fun w => -(q / w)) U hU (ha q) (hb q)
  have hc := ((differentiableOn_const (c := (1 : ℂ))).add hi).mul
    ((differentiableOn_const (c := (1 : ℂ))).add
      (differentiableOn_id : DifferentiableOn ℂ (fun w : ℂ => w) U))
  exact ((hO.mul h0).sub ((hc.mul hE).mul h1)).sub (differentiableOn_const _)

private theorem first_power (q : ℂ) (n : ℕ) :
    (-q) ^ n * (q ^ 2) ^ Nat.choose n 2 = (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
  rw [show -q = (-1 : ℂ) * q by ring, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
  rw [show n + 2 * Nat.choose n 2 = n ^ 2 by
    rw [Nat.add_comm]; exact choose_square n]

private theorem second_power (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    ((-1 : ℂ) / q) ^ (n + 1) * (q ^ 2) ^ Nat.choose (n + 2) 2 =
      -((-1 : ℂ) ^ n * q ^ ((n + 1) ^ 2)) := by
  have he : 2 * Nat.choose (n + 2) 2 = (n + 1) ^ 2 + (n + 1) := by
    have h := choose_square (n + 2)
    nlinarith
  rw [div_pow, ← pow_mul, he, pow_add q ((n + 1) ^ 2) (n + 1),
    pow_succ (-1 : ℂ) n]
  field_simp [pow_ne_zero (n + 1) hq0] <;> ring

private theorem cleared_seed (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hqa : ‖q‖ < ‖a‖) (ha1 : ‖a‖ < 1) : clearedDifference q a = 0 := by
  have haPos : 0 < ‖a‖ := (norm_nonneg q).trans_lt hqa
  have ha : a ≠ 0 := norm_pos_iff.mp haPos
  have hQ := squareDisk q hq
  have hab : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hqdiv : q ^ 2 / (-q) = -q := by field_simp [hq0] <;> ring
  have hc : -(q ^ 2) / (-q) = q := by field_simp [hq0] <;> ring
  have hA : -(q ^ 2) / a⁻¹ = -(a * q ^ 2) := by
    field_simp [ha] <;> ring
  have hB : -(q ^ 2) / a = -(q ^ 2 / a) := by ring
  have hC : a * q ^ 2 / (-q) = -(a * q) := by field_simp [hq0] <;> ring
  have hD : a⁻¹ * q ^ 2 / (-q) = -(q / a) := by
    field_simp [ha, hq0] <;> ring
  have hE : -(a * a⁻¹ * q ^ 2 / (-q)) = q := by
    rw [hab, one_mul, hqdiv, neg_neg]
  have hF : -((-q) / (a * a⁻¹)) = q := by rw [hab, div_one, neg_neg]
  have hP0 : (-q) / (a * a⁻¹) = -q := by rw [hab, div_one]
  have hP1 : a * a⁻¹ / (-q) = (-1 : ℂ) / q := by rw [hab]; ring
  have hQA : ‖q ^ 2 / a‖ < ‖a‖ := by
    rw [norm_div, norm_pow, div_lt_iff₀ haPos]
    nlinarith [mul_pos (sub_pos.mpr hqa) (show 0 < ‖a‖ + ‖q‖ by positivity)]
  have hE1 : ‖-(a * q ^ 2)‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha1 hQ.le
  have hE2 : ‖-(q ^ 2 / a)‖ < 1 := by rw [norm_neg]; exact hQA.trans ha1
  have hO1 : ‖-(a * q)‖ < 1 := by
    rw [norm_neg, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha1 hq.le
  have hO2 : ‖-(q / a)‖ < 1 := by
    rw [norm_neg, norm_div, div_lt_iff₀ haPos, one_mul]
    exact hqa
  have he1 := finiteQPoch_ne_zero_of_norm_lt_one _ _ hE1 hQ
  have he2 := finiteQPoch_ne_zero_of_norm_lt_one _ _ hE2 hQ
  have ho1 := finiteQPoch_ne_zero_of_norm_lt_one _ _ hO1 hQ
  have ho2 := finiteQPoch_ne_zero_of_norm_lt_one _ _ hO2 hQ
  have hdom : RNotes.PartII.Chapter03.Entry_3_3_5.correctedDomain a a⁻¹ (-q) (q ^ 2) := by
    refine ⟨⟨hQ, ?_, ?_, ?_⟩, ?_, pow_ne_zero 2 hq0⟩
    · simpa only [one_div, inv_inv] using hQA
    · simpa only [one_div, inv_inv] using ha1
    · rw [hab, one_mul]; exact neg_ne_zero.mpr hq0
    · rw [hqdiv, norm_neg, one_div, inv_inv]; exact hqa
  have hden : RNotes.PartII.Chapter03.Entry_3_3_5.DenominatorAdmissible a a⁻¹ (-q) (q ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hB] using he2
    · simpa only [hA] using he1
    · simpa only [hC] using ho1
    · simpa only [hD] using ho2
  have h := RNotes.PartII.Chapter03.Entry_3_3_5.correctedIdentity hdom hden
  unfold RNotes.PartII.Chapter03.Entry_3_3_5.statement at h
  rw [RNotes.PartII.Chapter03.Entry_3_3_5.sourceRight_eq_sourceProduct hdom] at h
  have hL : RNotes.PartII.Chapter03.Entry_3_3_5.firstSeries a a⁻¹ (-q) (q ^ 2) =
      evenSeries q a := by
    unfold RNotes.PartII.Chapter03.Entry_3_3_5.firstSeries evenSeries quotSeries
    apply tsum_congr
    intro n
    unfold RNotes.PartII.Chapter03.Entry_3_3_5.firstTerm weight
    rw [hc, hA, hB, hP0, Nat.add_zero]
    calc
      poch q (q ^ 2) n /
          (poch (-(q ^ 2 / a)) (q ^ 2) n * poch (-(a * q ^ 2)) (q ^ 2) n) *
          (-q) ^ n * (q ^ 2) ^ Nat.choose n 2 =
        poch q (q ^ 2) n /
          (poch (-(q ^ 2 / a)) (q ^ 2) n * poch (-(a * q ^ 2)) (q ^ 2) n) *
          ((-q) ^ n * (q ^ 2) ^ Nat.choose n 2) := by ring
      _ = _ := by rw [first_power]; ring
  have hR : RNotes.PartII.Chapter03.Entry_3_3_5.secondSeries a a⁻¹ (-q) (q ^ 2) =
      -oddSeries q a := by
    unfold RNotes.PartII.Chapter03.Entry_3_3_5.secondSeries oddSeries quotSeries
    rw [← tsum_neg]
    apply tsum_congr
    intro n
    unfold RNotes.PartII.Chapter03.Entry_3_3_5.secondTerm weight
    rw [hc, hC, hD, hP1]
    calc
      poch q (q ^ 2) n /
          (poch (-(a * q)) (q ^ 2) (n + 1) * poch (-(q / a)) (q ^ 2) (n + 1)) *
          ((-1 : ℂ) / q) ^ (n + 1) * (q ^ 2) ^ Nat.choose (n + 2) 2 =
        poch q (q ^ 2) n /
          (poch (-(a * q)) (q ^ 2) (n + 1) * poch (-(q / a)) (q ^ 2) (n + 1)) *
          (((-1 : ℂ) / q) ^ (n + 1) * (q ^ 2) ^ Nat.choose (n + 2) 2) := by ring
      _ = _ := by rw [second_power q hq0]; ring
  have hp : RNotes.PartII.Chapter03.Entry_3_3_5.sourceProduct a a⁻¹ (-q) (q ^ 2) =
      (pinf q (q ^ 2) ^ 3 * pinf (q ^ 2) (q ^ 2)) / (eProd q a * oProd q a) := by
    unfold RNotes.PartII.Chapter03.Entry_3_3_5.sourceProduct eProd oProd
    rw [hc, hC, hD, hA, hB, hE, hF]
    ring
  rw [hL, hR, hp, inv_inv] at h
  have hne : eProd q a * oProd q a ≠ 0 := by
    unfold eProd oProd
    exact mul_ne_zero
      (mul_ne_zero (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ he1)
        (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ he2))
      (mul_ne_zero (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ ho1)
        (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ ho2))
  have hh := (eq_div_iff hne).mp h
  rw [cleared_eq q a hq he1 he2 ho1 ho2]
  linear_combination hh

private theorem cleared_all (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) : clearedDifference q a = 0 := by
  let U : Set ℂ := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hconn : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have hf : AnalyticOnNhd ℂ (clearedDifference q) U :=
    (cleared_diff q hq).analyticOnNhd hU
  let t : ℝ := (‖q‖ + 1) / 2
  have ht : 0 < t := by dsimp [t]; linarith [norm_nonneg q]
  have hn : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hqt : ‖q‖ < ‖(t : ℂ)‖ := by rw [hn]; dsimp [t]; linarith
  have ht1 : ‖(t : ℂ)‖ < 1 := by rw [hn]; dsimp [t]; linarith
  have htU : (t : ℂ) ∈ U :=
    norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg q) hqt)
  have hopen : IsOpen {z : ℂ | ‖q‖ < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz : ∀ᶠ z in 𝓝 (t : ℂ), clearedDifference q z = 0 := by
    filter_upwards [hopen.mem_nhds ⟨hqt, ht1⟩] with z hz
    exact cleared_seed q z hq hq0 hz.1 hz.2
  have heq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn htU hz
  exact heq ha

private theorem regular_pairs (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (horb : ∀ k : ℤ, a ≠ -(q ^ k)) (k : ℕ) :
    (∀ n : ℕ, poch (-(a * q ^ k)) (q ^ 2) n ≠ 0) ∧
    (∀ n : ℕ, poch (-(q ^ k / a)) (q ^ 2) n ≠ 0) := by
  have hA (j : ℤ) : 1 + a * q ^ j ≠ 0 := by
    intro hz
    apply horb (-j)
    have hmul : a * q ^ j = -1 := by linear_combination hz
    rw [zpow_neg]
    exact (mul_right_cancel₀ (zpow_ne_zero j hq0)) (by
      calc
        a * q ^ j = -1 := by linear_combination hz
        _ = -((q ^ j)⁻¹) * q ^ j := by
          rw [neg_mul, inv_mul_cancel₀ (zpow_ne_zero j hq0)])
  have hB (j : ℤ) : 1 + q ^ j / a ≠ 0 := by
    intro hz
    apply horb j
    have he : q ^ j / a = -1 := by linear_combination hz
    have hh := (div_eq_iff ha).mp he
    linear_combination hh
  constructor
  · apply poch_ne_zero_of
    intro n
    have hh := hA ((k + 2 * n : ℕ) : ℤ)
    rw [zpow_natCast, pow_add, pow_mul] at hh
    simpa only [mul_assoc] using hh
  · apply poch_ne_zero_of
    intro n
    have hh := hB ((k + 2 * n : ℕ) : ℤ)
    rw [zpow_natCast, pow_add, pow_mul] at hh
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh

private theorem phi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ramPhi (-q) = pinf q (q ^ 2) ^ 2 * pinf (q ^ 2) (q ^ 2) := by
  have hneg := neg_ne_zero.mpr hq0
  have hsq : (-q) * (-q) = q ^ 2 := by ring
  have hθ : ramPhi (-q) = ramanujanTheta (-q) (-q) := by
    unfold ramPhi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-q) (-q) (-q) hneg hneg (by ring) n,
      div_self hneg, one_zpow, one_mul]
    have hcast : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      cases n with
      | ofNat m => simp
      | negSucc m =>
          rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega]
          simp [neg_sq]
    rw [← zpow_natCast, hcast]
  rw [hθ, ramanujanTheta_eq_thetaProduct (-q) (-q) hneg hneg
    (by rw [hsq]; exact squareDisk q hq), ramanujanThetaProduct, hsq, neg_neg]
  ring

/-- Entry 12.3.2, (12.3.2). -/
theorem entry_12_3_2 (q a : ℂ) (h : Domain q a) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ (n ^ 2) /
        (poch (-a) (q ^ 2) (n + 1) * poch (-(q ^ 2 / a)) (q ^ 2) n)) -
      (1 + 1 / a) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ ((n + 1) ^ 2) /
          (poch (-(a * q)) (q ^ 2) (n + 1) * poch (-(q / a)) (q ^ 2) (n + 1))) =
      pinf q (q ^ 2) * ramPhi (-q) / (pinf (-a) q * pinf (-(q / a)) q) := by
  rcases h with ⟨hq, hq0, ha, horb⟩
  have hQ := squareDisk q hq
  obtain ⟨he1, he2⟩ := regular_pairs q a hq0 ha horb 2
  obtain ⟨ho1, ho2⟩ := regular_pairs q a hq0 ha horb 1
  simp only [pow_one] at ho1 ho2
  have hhead : 1 + a ≠ 0 := by
    intro hz
    apply horb 0
    rw [zpow_zero]
    linear_combination hz
  have hprod : eProd q a * oProd q a ≠ 0 := by
    unfold eProd oProd
    exact mul_ne_zero
      (mul_ne_zero (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ he1)
        (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ he2))
      (mul_ne_zero (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ ho1)
        (qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ ho2))
  have hD : pinf (-a) q * pinf (-(q / a)) q =
      (1 + a) * (eProd q a * oProd q a) := by
    have hstep : qPochhammerInfinity (-a) (q ^ 2) =
        (1 + a) * qPochhammerInfinity (-(a * q ^ 2)) (q ^ 2) := by
      have H := qPochhammerInfinity_eq_finite_mul_shift (-a) (q ^ 2) hQ 1
      have hf : Upstream.finiteQPoch (-a) (q ^ 2) 1 = 1 + a := by
        simpa only [Nat.zero_add, Upstream.finiteQPoch_zero, mul_one, sub_neg_eq_add] using
          (finiteQPoch_succ_head (-a) (q ^ 2) 0)
      rw [hf, pow_one, neg_mul] at H
      exact H
    unfold eProd oProd
    simp only [pinf]
    rw [qPochhammerInfinity_even_odd (-a) q hq,
      qPochhammerInfinity_even_odd (-(q / a)) q hq, hstep]
    rw [show (-a) * q = -(a * q) by ring,
      show (-(q / a)) * q = -(q ^ 2 / a) by ring]
    ring
  have hDne : pinf (-a) q * pinf (-(q / a)) q ≠ 0 := by
    rw [hD]
    exact mul_ne_zero hhead hprod
  have heven : evenSeries q a =
      (1 + a) * (∑' n : ℕ, (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ (n ^ 2) /
        (poch (-a) (q ^ 2) (n + 1) * poch (-(q ^ 2 / a)) (q ^ 2) n)) := by
    unfold evenSeries quotSeries
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [weight, Nat.add_zero, poch]
    rw [finiteQPoch_succ_head (-a) (q ^ 2) n,
      show (-a) * q ^ 2 = -(a * q ^ 2) by ring, sub_neg_eq_add]
    have h1 : Upstream.finiteQPoch (-(a * q ^ 2)) (q ^ 2) n ≠ 0 := he1 n
    have h2 : Upstream.finiteQPoch (-(q ^ 2 / a)) (q ^ 2) n ≠ 0 := he2 n
    field_simp [hhead, h1, h2] <;> ring
  have hzero := cleared_all q a hq hq0 ha
  rw [cleared_eq q a hq he1 he2 ho1 ho2] at hzero
  rw [heven] at hzero
  unfold oddSeries quotSeries weight at hzero
  rw [phi_product q hq hq0]
  apply (eq_div_iff hDne).2
  rw [hD]
  simp only [one_div]
  linear_combination hzero

end RNotes.PartI.Chapter12.Entry_12_3_2


