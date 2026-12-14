-- Prove2me | Definitions.hex_5c.hex_d8.Def_RNotes_P2M_PartI_entry_7_4_1_factors
-- name    : RNotes_P2M_PartI_entry_7_4_1_factors
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:26:14.515636+00:00
-- url     : https://prove2.me/theorems/5cd81fcd-a0b6-555b-86b6-621eb807fa43
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_7_4_1_factors
-- statement:
--   Support module `RNotes.P2M.PartI.entry_7_4_1_factors` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_7_4_1_factors of the rnote repository at d8d674d3.

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_a3.hex_4a.Def_RamanujanLostNotebook_PartI_ch07_ch07CoefficientOf
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_ff.hex_48.Def_RamanujanLostNotebook_PartI_ch07_ch07Residual
import Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1
import Mathlib
import Definitions.hex_9a.hex_40.Def_RNotes_P2M_PartI_entry_7_4_1_all_orders_aux_r3
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_4_1_factors`

Title: All-orders R expansion and regular coefficient factors.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.4.1, p. 193, qualitative assertion after the display.
Follows from: no rnote theorem. Partial input only: `RNotes.PartI.Chapter07.Entry_7_4_1_Proof.entry_7_4_1_cubic` (expansion to order x^3, a > 0) and `RNotes.PartI.Chapter07.Entry_7_4_1_Components.R_converges` (a > 0, x > 0). rnote records the all-orders a(1-a) factor claim as unformalized in the String `RNotes.PartI.Chapter07.Entry_7_4_1.candidateTranscriptionStatus`.
Difference: rnote does not prove this node: the all-orders right-hand expansion of `ch07RLog a` and the factorization of every coefficient from degree 2 on as a(1-a) times a cofactor continuous on (-1/4, ∞) are absent from rnote.
Difference: domain a > -1/4 versus rnote a > 0.
Difference: coefficients are defined by `ch07CoefficientOf` (iterated right-hand limits of `ch07Residual`); rnote has no counterpart.
Difference: the continued fraction, positivity, convergence and log-versus-value differences are as in `entry_7_4_1_prefix`.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
open Topology

/-- Real forward continuant with prescribed first two values. -/
private noncomputable def entry741Seq (c : ℕ → ℝ) (u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | n + 2 => entry741Seq c u v (n + 1) + c (n + 2) * entry741Seq c u v n

/-- The cone of pairs (u,v) with 0 ≤ u and u/2 ≤ v is invariant
under the continuant recurrence with partial numerator at least -1/4. -/
private theorem entry741_growth (c f : ℕ → ℝ)
    (hc : ∀ n, -(1 / 4 : ℝ) ≤ c n)
    (hrec : ∀ n, f (n + 2) = f (n + 1) + c (n + 2) * f n)
    (h0 : 0 ≤ f 0) (h1 : f 0 / 2 ≤ f 1) :
    ∀ n, 0 ≤ f n ∧ f n / 2 ≤ f (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨by linarith only [ih.1, ih.2], ?_⟩
    change f (n + 1) / 2 ≤ f (n + 2)
    rw [hrec n]
    have h := mul_nonneg
      (show 0 ≤ c (n + 2) + 1 / 4 by linarith only [hc (n + 2)]) ih.1
    nlinarith only [h, ih.2]

/-- Convergence and strict positivity on the full real parameter domain.
The argument uses only forward continuants, avoiding a bridge to backward
tails. -/
private theorem entry741_forward_converges (a x : ℝ)
    (ha : -1 / 4 < a) (hx : 0 < x) :
    0 < ch07RR a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1)
        ((ch07RR a x : ℝ) : ℂ) := by
  let c : ℕ → ℝ := fun n => a * Real.exp (-(n : ℝ) * x)
  let p : ℕ → ℝ := entry741Seq c 1 1
  let q : ℕ → ℝ := entry741Seq c 1 (1 + c 1)
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = 1 := rfl
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = 1 + c 1 := rfl
  have hpstep (n : ℕ) : p (n + 2) = p (n + 1) + c (n + 2) * p n := rfl
  have hqstep (n : ℕ) : q (n + 2) = q (n + 1) + c (n + 2) * q n := rfl
  have hexp_le (n : ℕ) : Real.exp (-(n : ℝ) * x) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.le
  have hcge (n : ℕ) : -(1 / 4 : ℝ) ≤ c n := by
    dsimp only [c]
    by_cases ha0 : 0 ≤ a
    · have h := mul_nonneg ha0 (Real.exp_pos (-(n : ℝ) * x)).le
      linarith
    · have h := mul_le_mul_of_nonpos_left (hexp_le n) (le_of_not_ge ha0)
      rw [mul_one] at h
      linarith
  have hcabs (n : ℕ) : |c n| ≤ |a| := by
    dsimp only [c]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |a| * Real.exp (-(n : ℝ) * x) ≤ |a| * 1 :=
        mul_le_mul_of_nonneg_left (hexp_le n) (abs_nonneg a)
      _ = |a| := mul_one _
  have hqgrowth : ∀ n, 0 ≤ q n ∧ q n / 2 ≤ q (n + 1) :=
    entry741_growth c q hcge hqstep
      (by rw [hq0]; norm_num)
      (by rw [hq0, hq1]; linarith [hcge 1])
  have hqpos (n : ℕ) : 0 < q n := by
    induction n with
    | zero => rw [hq0]; norm_num
    | succ n ih => linarith only [ih, (hqgrowth n).2]
  let w : ℕ → ℝ := fun n => (1 + 2 * |a|) * p n - q n
  have hw0 : w 0 = 2 * |a| := by
    dsimp only [w]
    rw [hp0, hq0]
    ring
  have hw1 : w 1 = 2 * |a| - c 1 := by
    dsimp only [w]
    rw [hp1, hq1]
    ring
  have hwstep (n : ℕ) : w (n + 2) = w (n + 1) + c (n + 2) * w n := by
    dsimp only [w]
    rw [hpstep n, hqstep n]
    ring
  have hwgrowth : ∀ n, 0 ≤ w n ∧ w n / 2 ≤ w (n + 1) :=
    entry741_growth c w hcge hwstep
      (by rw [hw0]; positivity)
      (by rw [hw0, hw1]; linarith [hcabs 1, le_abs_self (c 1)])
  let r : ℕ → ℝ := fun n => p n / q n
  have hA : 0 < 1 + 2 * |a| := by positivity
  have hrlower (n : ℕ) : 1 / (1 + 2 * |a|) ≤ r n := by
    change 1 / (1 + 2 * |a|) ≤ p n / q n
    apply (div_le_div_iff₀ hA (hqpos n)).2
    have h := (hwgrowth n).1
    dsimp only [w] at h
    nlinarith only [h]
  let det : ℕ → ℝ := fun n => p n * q (n + 1) - p (n + 1) * q n
  have hdet (n : ℕ) : det (n + 1) = -c (n + 2) * det n := by
    dsimp only [det]
    rw [hpstep n, hqstep n]
    ring
  have hdist_eq (n : ℕ) :
      dist (r n) (r (n + 1)) = |det n| / (q n * q (n + 1)) := by
    rw [Real.dist_eq]
    have h : r n - r (n + 1) = det n / (q n * q (n + 1)) := by
      dsimp only [r, det]
      field_simp [(hqpos n).ne', (hqpos (n + 1)).ne'] <;> ring
    rw [h, abs_div, abs_of_pos (mul_pos (hqpos n) (hqpos (n + 1)))]
  have hdiff (n : ℕ) :
      dist (r (n + 1)) (r (n + 2)) ≤
        (4 * |c (n + 2)|) * dist (r n) (r (n + 1)) := by
    rw [hdist_eq (n + 1), hdist_eq n, hdet n, abs_mul, abs_neg]
    have hq4 : q n ≤ 4 * q (n + 2) := by
      linarith only [(hqgrowth n).2, (hqgrowth (n + 1)).2]
    have hden : q n * q (n + 1) / 4 ≤ q (n + 1) * q (n + 2) := by
      have hm := mul_le_mul_of_nonneg_right hq4 (hqpos (n + 1)).le
      nlinarith only [hm]
    have hdenpos : 0 < q n * q (n + 1) / 4 :=
      div_pos (mul_pos (hqpos n) (hqpos (n + 1))) (by norm_num)
    calc
      |c (n + 2)| * |det n| / (q (n + 1) * q (n + 2)) ≤
          |c (n + 2)| * |det n| / (q n * q (n + 1) / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          hdenpos hden
      _ = (4 * |c (n + 2)|) * (|det n| / (q n * q (n + 1))) := by
        field_simp [(hqpos n).ne', (hqpos (n + 1)).ne'] <;> ring
  let K : ℝ := dist (r 0) (r 1) + 1
  let g : ℕ → ℝ := fun n => 4 * |c (n + 2)| + 1 / 2
  let d : ℕ → ℝ := fun n => K * ∏ i ∈ Finset.range n, g i
  have hK : 0 < K := by
    dsimp only [K]
    have h : 0 ≤ dist (r 0) (r 1) := dist_nonneg
    linarith
  have hgpos (n : ℕ) : 0 < g n := by
    dsimp only [g]
    have h := abs_nonneg (c (n + 2))
    linarith
  have hdpos (n : ℕ) : 0 < d n :=
    mul_pos hK (Finset.prod_pos fun i _ => hgpos i)
  have hdsucc (n : ℕ) : d (n + 1) = d n * g n := by
    simp only [d, Finset.prod_range_succ, mul_assoc]
  have hbound : ∀ n, dist (r n) (r (n + 1)) ≤ d n := by
    intro n
    induction n with
    | zero =>
      simp only [d, Finset.prod_range_zero, mul_one, K]
      linarith
    | succ n ih =>
      change dist (r (n + 1)) (r (n + 2)) ≤ d (n + 1)
      rw [hdsucc n]
      calc
        _ ≤ (4 * |c (n + 2)|) * dist (r n) (r (n + 1)) := hdiff n
        _ ≤ (4 * |c (n + 2)|) * d n :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = d n * (4 * |c (n + 2)|) := mul_comm _ _
        _ ≤ d n * g n :=
          mul_le_mul_of_nonneg_left (by dsimp only [g]; linarith) (hdpos n).le
  have hexpT : Tendsto (fun n : ℕ => Real.exp (-((n + 2 : ℕ) : ℝ) * x))
      atTop (nhds 0) := by
    have hn : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hn' : Tendsto (fun n : ℕ => -((n + 2 : ℕ) : ℝ) * x) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hn.atTop_mul_const hx)).congr fun n => by
        simp only [Function.comp]
        ring
    exact Real.tendsto_exp_atBot.comp hn'
  have hc_eq (n : ℕ) :
      |c (n + 2)| = |a| * Real.exp (-((n + 2 : ℕ) : ℝ) * x) := by
    dsimp only [c]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcT : Tendsto (fun n : ℕ => |c (n + 2)|) atTop (nhds 0) := by
    simpa only [hc_eq, mul_zero] using (hexpT.const_mul |a|)
  have hgT : Tendsto g atTop (nhds (1 / 2 : ℝ)) := by
    simpa only [g, mul_zero, zero_add] using
      ((hcT.const_mul (4 : ℝ)).add_const (1 / 2 : ℝ))
  have hsum : Summable d := by
    refine summable_of_ratio_test_tendsto_lt_one (l := (1 / 2 : ℝ))
      (by norm_num) (Eventually.of_forall fun n => (hdpos n).ne') ?_
    have hr (n : ℕ) : ‖d (n + 1)‖ / ‖d n‖ = g n := by
      rw [Real.norm_of_nonneg (hdpos (n + 1)).le,
        Real.norm_of_nonneg (hdpos n).le, hdsucc n]
      field_simp [(hdpos n).ne'] <;> ring
    simp_rw [hr]
    exact hgT
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable d hbound hsum)
  have hLlower : 1 / (1 + 2 * |a|) ≤ L := ge_of_tendsto' hL hrlower
  have hLpos : 0 < L := lt_of_lt_of_le (div_pos one_pos hA) hLlower
  let C : ℕ → ℂ × ℂ := ch07Continuants (ch07RRNumerator a x) (fun _ => 1)
  have hpairAux : ∀ n : ℕ,
      C n = ((p n : ℂ), (q n : ℂ)) ∧
      C (n + 1) = ((p (n + 1) : ℂ), (q (n + 1) : ℂ)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · change ((1 : ℂ), (1 : ℂ)) = ((p 0 : ℂ), (q 0 : ℂ))
        simp [hp0, hq0]
      · change ((1 : ℂ), 1 + ch07RRNumerator a x 1) =
          ((p 1 : ℂ), (q 1 : ℂ))
        simp [hp1, hq1, ch07RRNumerator, c]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change
        (1 * (C (n + 1)).1 + ch07RRNumerator a x (n + 2) * (C n).1,
         1 * (C (n + 1)).2 + ch07RRNumerator a x (n + 2) * (C n).2) =
        ((p (n + 2) : ℂ), (q (n + 2) : ℂ))
      rw [ih.1, ih.2, hpstep n, hqstep n]
      simp [ch07RRNumerator, c]
      constructor <;> left <;> left <;> congr 1 <;> ring
  have hpair (n : ℕ) :
      ch07Continuants (ch07RRNumerator a x) (fun _ => 1) n =
        ((p n : ℂ), (q n : ℂ)) := (hpairAux n).1
  have hcomplex (n : ℕ) :
      ch07Convergent (ch07RRNumerator a x) (fun _ => 1) n = (r n : ℂ) := by
    unfold ch07Convergent
    rw [hpair n]
    simp [r, Complex.ofReal_div]
  have hreal : Tendsto (fun n : ℕ =>
      (ch07Convergent (ch07RRNumerator a x) (fun _ => 1) n).re)
      atTop (nhds L) := by
    refine hL.congr' (Eventually.of_forall fun n => ?_)
    change r n = (ch07Convergent (ch07RRNumerator a x) (fun _ => 1) n).re
    rw [hcomplex n]
    simp
  have hRR : ch07RR a x = L := by
    unfold ch07RR
    exact Tendsto.limUnder_eq hreal
  rw [hRR, ch07CFConverges]
  refine ⟨hLpos, ?_, ?_⟩
  · apply Eventually.of_forall
    intro n
    rw [hpair n]
    change (q n : ℂ) ≠ 0
    exact_mod_cast (hqpos n).ne'
  · have hLc := hL.ofReal
    refine hLc.congr' (Eventually.of_forall fun n => ?_)
    change (r n : ℂ) = ch07Convergent (ch07RRNumerator a x) (fun _ => 1) n
    exact (hcomplex n).symm

/-- Identification of the platform's recursively defined coefficients from
any producer of scaled polynomial-remainder limits. -/
private theorem entry741_extract (G : ℝ → ℝ) (c : ℕ → ℝ)
    (h : ∀ n : ℕ,
      Tendsto (fun x : ℝ => (G x - ∑ i ∈ Finset.range n, c i * x ^ i) / x ^ n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c n))) :
    ∀ n, ch07CoefficientOf G n = c n := by
  have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have hne : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x ≠ 0 := by
    filter_upwards [hpos] with x hx
    exact ne_of_gt hx
  have hr : ∀ n : ℕ, ch07Residual G n =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun x : ℝ => (G x - ∑ i ∈ Finset.range n, c i * x ^ i) / x ^ n) := by
    intro n
    induction n with
    | zero =>
      exact Eventually.of_forall fun x => by simp [ch07Residual]
    | succ n ih =>
      have ht : Tendsto (ch07Residual G n) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c n)) :=
        (h n).congr' ih.symm
      have hl : Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (ch07Residual G n) = c n :=
        Tendsto.limUnder_eq ht
      filter_upwards [ih, hne] with x hx hnx
      rw [ch07Residual, hl]
      change (ch07Residual G n x - c n) / x =
        (G x - ∑ i ∈ Finset.range (n + 1), c i * x ^ i) / x ^ (n + 1)
      rw [hx, Finset.sum_range_succ, pow_succ]
      field_simp [hnx] <;> ring
  intro n
  unfold ch07CoefficientOf
  exact Tendsto.limUnder_eq ((h n).congr' (hr n).symm)

theorem entry_7_4_1_factors :
    (∀ a : ℝ, -1 / 4 < a → (∀ x : ℝ, 0 < x → 0 < ch07RR a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((ch07RR a x : ℝ) : ℂ))) ∧
    (∀ a : ℝ, -1 / 4 < a → ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => ch07RLog a x -
        ∑ n ∈ Finset.Icc 1 N, ch07CoefficientOf (ch07RLog a) n * x ^ n)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ N)) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ d : ℝ → ℝ,
      ContinuousOn d (Set.Ioi (-1 / 4)) ∧
      ∀ a : ℝ, -1 / 4 < a → ch07CoefficientOf (ch07RLog a) n = a * (1 - a) * d a := by
  refine ⟨(fun a ha x hx => entry741_forward_converges a x ha hx),?_,?_⟩
  · intro a ha N hN
    exact Entry741AllOrders.expansion N a ha
  · intro n hn
    exact Entry741AllOrders.factor n hn
end RamanujanLostNotebook.PartI


