-- Prove2me | Definitions.hex_5b.hex_5e.Def_RNotes_PartI_Chapter12_Entry_12_4_4
-- name    : RNotes_PartI_Chapter12_Entry_12_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:51:37.849625+00:00
-- url     : https://prove2.me/theorems/5b5e6d3e-d69d-520f-9f69-05b691d27106
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_4_4
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 53 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_4_4 of the rnote repository at 10f18208.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
import Definitions.hex_57.hex_ba.Def_RNotes_PartII_Chapter07_Entry_7_2_2_Durfee
import Definitions.hex_35.hex_1f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.4.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.4.4.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_4_4` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_4_4

open RNotes RNotes.PartI.Chapter12

open Filter
open scoped Topology BigOperators
open RNotes.PartII.Chapter06.ClearedSeed637

noncomputable section

local notation "fp" => Upstream.finiteQPoch
local notation "ip" => qPochhammerInfinity
private def E (b : ℂ) : ℂ := ip b b
private def P (b x : ℂ) : ℂ := ip x b * ip (b / x) b

private theorem disk_pow (b : ℂ) (hb : ‖b‖ < 1) (m : ℕ) (hm : m ≠ 0) :
    ‖b ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg b) hb hm

private theorem square_ge (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
    simpa [pow_two] using h

private theorem head (b x : ℂ) (hb : ‖b‖ < 1) :
    ip x b = (1 - x) * ip (x * b) b := by
  simpa [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero] using
    qPochhammerInfinity_eq_finite_mul_shift x b hb 1

private theorem prefix_ne (b x : ℂ) (hb : ‖b‖ < 1) (h : ip x b ≠ 0)
    (n : ℕ) : fp x b n ≠ 0 := by
  intro hz
  apply h
  have he : ip x b = fp x b n * ip (x * b ^ n) b :=
    qPochhammerInfinity_eq_finite_mul_shift x b hb n
  rw [he, hz, zero_mul]

private def tail (b x : ℂ) (n : ℕ) : ℂ := ip (x * b ^ n) b

private theorem tail_step (b x : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    tail b x n = (1 - x * b ^ n) * tail b x (n + 1) := by
  unfold tail
  rw [head b (x * b ^ n) hb, pow_succ, mul_assoc]

private def clearTerm (b x : ℂ) (e i j : ℕ → ℕ) (n : ℕ) : ℂ :=
  b ^ (e n) * tail b x (i n) * tail b (b / x) (j n)

private def clear (b : ℂ) (e i j : ℕ → ℕ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, clearTerm b x e i j n

private def SC (b x : ℂ) : ℂ :=
  clear b (fun n => n ^ 2) (fun n => n + 1) id x

private def GC (b x : ℂ) : ℂ :=
  clear b (fun n => n ^ 2 + n) (fun n => n + 1) (fun n => n + 1) x

private def S (b x : ℂ) : ℂ :=
  ∑' n : ℕ, b ^ (n ^ 2) / (fp x b (n + 1) * fp (b / x) b n)

private def G (b x : ℂ) : ℂ :=
  ∑' n : ℕ, b ^ (n ^ 2 + n) / (fp x b (n + 1) * fp (b / x) b (n + 1))

private theorem clear_bound (b x : ℂ) (hb : ‖b‖ < 1)
    (e i j : ℕ → ℕ) (he : ∀ n, n ≤ e n)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbd : ∀ y : ℂ, ‖y‖ ≤ M → ‖ip y b‖ ≤ K)
    (hx : ‖x‖ ≤ M) (hy : ‖b / x‖ ≤ M) (n : ℕ) :
    ‖clearTerm b x e i j n‖ ≤ K ^ 2 * ‖b‖ ^ n := by
  have ht (y : ℂ) (hy' : ‖y‖ ≤ M) (m : ℕ) : ‖tail b y m‖ ≤ K := by
    apply hbd
    rw [norm_mul, norm_pow]
    calc
      ‖y‖ * ‖b‖ ^ m ≤ M * 1 :=
        mul_le_mul hy' (pow_le_one₀ (norm_nonneg b) hb.le)
          (pow_nonneg (norm_nonneg b) m) hM
      _ = M := mul_one M
  have hp : ‖b‖ ^ (e n) ≤ ‖b‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg b) hb.le (he n)
  simp only [clearTerm, norm_mul, norm_pow]
  calc
    _ ≤ ‖b‖ ^ n * K * K :=
      mul_le_mul (mul_le_mul hp (ht x hx (i n))
        (norm_nonneg _) (pow_nonneg (norm_nonneg b) n))
        (ht (b / x) hy (j n)) (norm_nonneg _)
        (mul_nonneg (pow_nonneg (norm_nonneg b) n) hK)
    _ = _ := by ring

private theorem clear_summable (b x : ℂ) (hb : ‖b‖ < 1)
    (e i j : ℕ → ℕ) (he : ∀ n, n ≤ e n) :
    Summable (clearTerm b x e i j) := by
  let M := ‖x‖ + ‖b / x‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨K, hK, hbd⟩ := finite_and_infinite_pochhammer_uniform_bound637 b hb M hM
  have hs : Summable (fun n : ℕ => K ^ 2 * ‖b‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left _
  apply Summable.of_norm_bounded hs
  exact clear_bound b x hb e i j he M K hM hK
    (fun y hy => (hbd y hy).2)
    (by dsimp [M]; linarith [norm_nonneg (b / x)])
    (by dsimp [M]; linarith [norm_nonneg x])

private theorem div_diff (b x : ℂ) (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => b / z) x := by
  have hc : DifferentiableAt ℂ (fun _ : ℂ => b) x := by fun_prop
  exact hc.div differentiableAt_id hx

private theorem P_diff (b : ℂ) (hb : ‖b‖ < 1) (x : ℂ) (hx : x ≠ 0) :
    DifferentiableAt ℂ (P b) x := by
  have h1 := poch_differentiable637 b hb x
  have h2 := (poch_differentiable637 b hb (b / x)).comp x (div_diff b x hx)
  exact h1.mul h2

private theorem clear_diff (b : ℂ) (hb : ‖b‖ < 1)
    (e i j : ℕ → ℕ) (he : ∀ n, n ≤ e n) (x : ℂ) (hx : x ≠ 0) :
    DifferentiableAt ℂ (clear b e i j) x := by
  let F : ℂ → ℝ := fun z => ‖z‖ + ‖b / z‖
  let M : ℝ := F x + 1
  have hM : 0 ≤ M := by dsimp [M, F]; positivity
  have hc : ContinuousAt F x :=
    continuousAt_id.norm.add (div_diff b x hx).continuousAt.norm
  have hlt : F x < M := by dsimp [M]; linarith
  have hnear : ∀ᶠ z in 𝓝 x, F z < M :=
    hc.tendsto.eventually (isOpen_Iio.mem_nhds hlt)
  have hn : ({0}ᶜ : Set ℂ) ∩ {z | F z < M} ∈ 𝓝 x :=
    inter_mem (isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set ℂ) from hx)) hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨K, hK, hbd⟩ := finite_and_infinite_pochhammer_uniform_bound637 b hb M hM
  have hs : Summable (fun n : ℕ => K ^ 2 * ‖b‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left _
  have hterms (n : ℕ) : DifferentiableOn ℂ
      (fun z => clearTerm b z e i j n) (Metric.ball x δ) := by
    intro z hz
    have hz0 : z ≠ 0 := (hball hz).1
    have h1 := (poch_differentiable637 b hb (z * b ^ (i n))).comp z
      (differentiableAt_id.mul_const (b ^ (i n)))
    have h2 := (poch_differentiable637 b hb (b / z * b ^ (j n))).comp z
      ((div_diff b z hz0).mul_const (b ^ (j n)))
    exact ((h1.const_mul (b ^ (e n))).mul h2).differentiableWithinAt
  have hmajor (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball x δ) :
      ‖clearTerm b z e i j n‖ ≤ K ^ 2 * ‖b‖ ^ n := by
    have hh : ‖z‖ + ‖b / z‖ < M := (hball hz).2
    exact clear_bound b z hb e i j he M K hM hK
      (fun y hy => (hbd y hy).2)
      (by linarith [norm_nonneg (b / z)]) (by linarith [norm_nonneg z]) n
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    hs hterms Metric.isOpen_ball hmajor
  exact hd.differentiableAt (Metric.ball_mem_nhds x hδ)

private theorem clear_eq (b x : ℂ) (hb : ‖b‖ < 1) (hp : P b x ≠ 0)
    (e i j : ℕ → ℕ) :
    clear b e i j x =
      P b x * (∑' n : ℕ, b ^ (e n) / (fp x b (i n) * fp (b / x) b (j n))) := by
  have hx : ip x b ≠ 0 := by
    intro h; apply hp; simp [P, h]
  have hy : ip (b / x) b ≠ 0 := by
    intro h; apply hp; simp [P, h]
  unfold clear
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have h1 : ip x b = fp x b (i n) * tail b x (i n) :=
    qPochhammerInfinity_eq_finite_mul_shift x b hb (i n)
  have h2 : ip (b / x) b = fp (b / x) b (j n) * tail b (b / x) (j n) :=
    qPochhammerInfinity_eq_finite_mul_shift (b / x) b hb (j n)
  unfold clearTerm P
  rw [h1, h2]
  have hcancel (u v p t w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
      w * p * t = (u * p * (v * t)) * (w / (u * v)) := by
    field_simp [hu, hv] <;> ring
  exact hcancel _ _ _ _ _ (prefix_ne b x hb hx _) (prefix_ne b (b / x) hb hy _)

private theorem SC_eq (b x : ℂ) (hb : ‖b‖ < 1) (hp : P b x ≠ 0) :
    SC b x = P b x * S b x :=
  clear_eq b x hb hp (fun n => n ^ 2) (fun n => n + 1) id

private theorem GC_eq (b x : ℂ) (hb : ‖b‖ < 1) (hp : P b x ≠ 0) :
    GC b x = P b x * G b x :=
  clear_eq b x hb hp (fun n => n ^ 2 + n) (fun n => n + 1) (fun n => n + 1)

-- A telescoping identity for the cleared sums; no division by P occurs.
private theorem clear_tel (b x : ℂ) (hb : ‖b‖ < 1) (hx : x ≠ 0) (n : ℕ) :
    clearTerm b x (fun k => k ^ 2) (fun k => k + 1) id n -
        x * clearTerm b x (fun k => k ^ 2 + k) (fun k => k + 1) (fun k => k + 1) n =
      clearTerm b x (fun k => k ^ 2) id id n -
        clearTerm b x (fun k => k ^ 2) id id (n + 1) := by
  simp only [clearTerm, id_eq]
  rw [tail_step b x hb n, tail_step b (b / x) hb n]
  have he : b ^ ((n + 1) ^ 2) = b ^ (n ^ 2) * (b ^ n) ^ 2 * b := by
    rw [show (n + 1) ^ 2 = n ^ 2 + n * 2 + 1 by ring,
      pow_succ, pow_add b (n ^ 2) (n * 2), pow_mul]
  rw [he, pow_add b (n ^ 2) n]
  have halg (u v p t : ℂ) :
      u * p * ((1 - b / x * v) * t) - x * (u * v * p * t) =
        u * ((1 - x * v) * p) * ((1 - b / x * v) * t) -
          u * v ^ 2 * b * p * t := by
    field_simp [hx] <;> ring
  exact halg _ _ _ _

private theorem SC_GC (b x : ℂ) (hb : ‖b‖ < 1) (hx : x ≠ 0) :
    SC b x = P b x + x * GC b x := by
  have hs := clear_summable b x hb (fun n => n ^ 2) (fun n => n + 1) id square_ge
  have hg := clear_summable b x hb (fun n => n ^ 2 + n)
    (fun n => n + 1) (fun n => n + 1) (fun n => by
      change n ≤ n ^ 2 + n
      exact (square_ge n).trans (by omega))
  have hc := clear_summable b x hb (fun n => n ^ 2) id id square_ge
  have hc' : Summable (fun n : ℕ => clearTerm b x (fun k => k ^ 2) id id (n + 1)) :=
    (summable_nat_add_iff 1).2 hc
  have he : (∑' n : ℕ, (clearTerm b x (fun k => k ^ 2) (fun k => k + 1) id n -
        x * clearTerm b x (fun k => k ^ 2 + k) (fun k => k + 1) (fun k => k + 1) n)) =
      ∑' n : ℕ, (clearTerm b x (fun k => k ^ 2) id id n -
        clearTerm b x (fun k => k ^ 2) id id (n + 1)) :=
    tsum_congr (clear_tel b x hb hx)
  rw [hs.tsum_sub (hg.mul_left x), tsum_mul_left, hc.tsum_sub hc'] at he
  have hhead : clearTerm b x (fun n => n ^ 2) id id 0 = P b x := by
    simp [clearTerm, tail, P]
  have hsum := hc.tsum_eq_zero_add
  rw [hhead] at hsum
  unfold SC GC clear
  linear_combination he + hsum

private theorem SC_inv (b x : ℂ) :
    SC b x⁻¹ = SC b x := by
  unfold SC clear
  apply tsum_congr
  intro n
  simp only [clearTerm, tail, id_eq, div_inv_eq_mul]
  have h1 : x⁻¹ * b ^ (n + 1) = b / x * b ^ n := by
    rw [pow_succ, div_eq_mul_inv]; ring
  have h2 : b * x * b ^ n = x * b ^ (n + 1) := by
    rw [pow_succ]; ring
  rw [h1, h2]
  ring

private theorem GC_swap (b x : ℂ) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    GC b (b / x) = GC b x := by
  have h : b / (b / x) = x := by field_simp [hb0, hx]
  unfold GC clear
  apply tsum_congr
  intro n
  simp only [clearTerm, h]
  ring

private theorem P_inv (b x : ℂ) (hb : ‖b‖ < 1) (hx : x ≠ 0) :
    P b x⁻¹ = -x⁻¹ * P b x := by
  have h1 : ip x b = (1 - x) * ip (b * x) b := by
    simpa only [mul_comm x b] using head b x hb
  have h2 : ip x⁻¹ b = (1 - x⁻¹) * ip (b / x) b := by
    simpa only [div_eq_mul_inv, mul_comm x⁻¹ b] using head b x⁻¹ hb
  unfold P
  rw [div_inv_eq_mul, h1, h2]
  field_simp [hx] <;> ring

private theorem P_shift (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    P b (x * b) = -x⁻¹ * P b x := by
  calc
    P b (x * b) = P b x⁻¹ := by
      unfold P
      rw [show b / (x * b) = x⁻¹ by field_simp [hb0, hx], div_inv_eq_mul]
      rw [mul_comm b x, mul_comm (ip (x * b) b)]
    _ = _ := P_inv b x hb hx

private theorem GC_shift (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    GC b (x * b) = (x + 1) * P b x + x ^ 2 * GC b x := by
  have hs := SC_GC b x hb hx
  have hi := SC_GC b x⁻¹ hb (inv_ne_zero hx)
  rw [SC_inv b x, P_inv b x hb hx] at hi
  have hh : x * SC b x = -P b x + GC b x⁻¹ := by
    calc
      _ = x * (-x⁻¹ * P b x + x⁻¹ * GC b x⁻¹) := by rw [hi]
      _ = _ := by field_simp [hx] <;> ring
  have hsw := GC_swap b (x * b) hb0 (mul_ne_zero hx hb0)
  rw [show b / (x * b) = x⁻¹ by field_simp [hb0, hx]] at hsw
  rw [← hsw]
  linear_combination -hh + x * hs

private theorem SC_shift (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    SC b (x * b) = (-x⁻¹ + x * b) * P b x + x ^ 2 * b * SC b x := by
  rw [SC_GC b (x * b) hb (mul_ne_zero hx hb0), P_shift b x hb hb0 hx,
    GC_shift b x hb hb0 hx, SC_GC b x hb hx]
  ring

private theorem P_shift2 (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    P b (x * b ^ 2) = (x ^ 2 * b)⁻¹ * P b x := by
  rw [show x * b ^ 2 = (x * b) * b by ring,
    P_shift b (x * b) hb hb0 (mul_ne_zero hx hb0), P_shift b x hb hb0 hx]
  field_simp [hx, hb0] <;> ring

private theorem P_one (b : ℂ) (hb : ‖b‖ < 1) : P b 1 = 0 := by
  have h : ip 1 b = 0 := by rw [head b 1 hb]; simp
  simp [P, h]

private theorem GC_one (b : ℂ) (hb : ‖b‖ < 1) : GC b 1 = E b := by
  have hE : E b ≠ 0 := eulerPochhammerInfinity_ne_zero b hb
  have hbb : ‖b * b‖ < 1 := by
    rw [← pow_two]; exact disk_pow b hb 2 (by decide)
  have hne : ∀ n : ℕ, fp (b * b) b n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ hbb hb
  have hDur := RNotes.PartII.Chapter07.Entry_7_2_2.durfee b b hb hne
  have hhead : E b = (1 - b) * ip (b * b) b := head b b hb
  have hsum : (∑' n : ℕ, b ^ (n ^ 2 + n) / (fp b b n * fp b b (n + 1))) =
      (E b)⁻¹ := by
    calc
      _ = (1 - b)⁻¹ * (∑' n : ℕ, b ^ n * b ^ (n ^ 2) /
          (fp b b n * fp (b * b) b n)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        have hh : fp b b (n + 1) = (1 - b) * fp (b * b) b n :=
          finiteQPoch_succ_head b b n
        rw [hh, pow_add]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = _ := by
        rw [hDur, ← mul_inv, ← hhead]
  have htail (n : ℕ) : tail b b n = E b / fp b b n := by
    apply (eq_div_iff (finiteEulerPochhammer_ne_zero b hb n)).2
    have hh : E b = fp b b n * tail b b n :=
      qPochhammerInfinity_eq_finite_mul_shift b b hb n
    rw [mul_comm]
    exact hh.symm
  have hc : GC b 1 = E b ^ 2 *
      (∑' n : ℕ, b ^ (n ^ 2 + n) / (fp b b n * fp b b (n + 1))) := by
    unfold GC clear
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have h1 : tail b 1 (n + 1) = tail b b n := by
      unfold tail
      rw [one_mul, pow_succ']
    simp only [clearTerm, div_one, h1, htail]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hc, hsum]
  field_simp [hE] <;> ring

private theorem SC_shift2 (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    SC b (x * b ^ 2) =
      ((x ^ 2 * b)⁻¹ - b ^ 2 - x * b ^ 3 + x ^ 3 * b ^ 4) * P b x +
        x ^ 4 * b ^ 4 * SC b x := by
  rw [show x * b ^ 2 = (x * b) * b by ring,
    SC_shift b (x * b) hb hb0 (mul_ne_zero hx hb0),
    P_shift b x hb hb0 hx, SC_shift b x hb hb0 hx]
  generalize P b x = p
  generalize SC b x = s
  field_simp [hx, hb0] <;> ring

private theorem P_mul_neg (b x : ℂ) (hb : ‖b‖ < 1) :
    P b x * P b (-x) = P (b ^ 2) (x ^ 2) := by
  unfold P
  rw [div_neg]
  calc
    _ = (ip x b * ip (-x) b) *
        (ip (b / x) b * ip (-(b / x)) b) := by ring
    _ = _ := by
      rw [qPochhammerInfinity_mul_neg x b hb,
        qPochhammerInfinity_mul_neg (b / x) b hb, div_pow]

private def X (q a : ℂ) : ℂ := -(a ^ 2 * q)

private def D (q a : ℂ) : ℂ :=
  P q (-a) * SC q a - P q a * SC q (-a)

private def H (q a : ℂ) : ℂ :=
  P (q ^ 4) (X q a) * D q a / (2 * a) +
    q * (P q a * P q (-a)) * GC (q ^ 4) (X q a)

private theorem X_div (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    q ^ 4 / X q a = -(q ^ 3 / a ^ 2) := by
  unfold X
  field_simp [ha, hq0] <;> ring

private theorem H_diff (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    DifferentiableAt ℂ (H q) a := by
  have h4 := disk_pow q hq 4 (by decide)
  have hx : X q a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) hq0)
  have dn : DifferentiableAt ℂ (fun z : ℂ => -z) a := by fun_prop
  have dx : DifferentiableAt ℂ (X q) a := by unfold X; fun_prop
  have dd : DifferentiableAt ℂ (fun z : ℂ => 2*z) a := by fun_prop
  have pp := P_diff q hq a ha
  have pn := (P_diff q hq (-a) (neg_ne_zero.mpr ha)).comp a dn
  have py := (P_diff (q ^ 4) h4 (X q a) hx).comp a dx
  have sp : DifferentiableAt ℂ (SC q) a :=
    clear_diff q hq (fun n => n ^ 2) (fun n => n + 1) id square_ge a ha
  have sn0 : DifferentiableAt ℂ (SC q) (-a) :=
    clear_diff q hq (fun n => n ^ 2) (fun n => n + 1) id square_ge (-a)
      (neg_ne_zero.mpr ha)
  have sn := sn0.comp a dn
  have gy0 : DifferentiableAt ℂ (GC (q ^ 4)) (X q a) :=
    clear_diff (q ^ 4) h4 (fun n => n ^ 2 + n)
      (fun n => n + 1) (fun n => n + 1) (fun n => by
        change n ≤ n ^ 2 + n
        exact (square_ge n).trans (by omega)) _ hx
  have gy := gy0.comp a dx
  unfold H D
  exact ((py.mul ((pn.mul sp).sub (pp.mul sn))).div dd
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha)).add
    (((pp.mul pn).const_mul q).mul gy)

set_option maxHeartbeats 1000000 in
private theorem D_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    D q (q ^ 2 * a) = a ^ 2 * q ^ 3 * D q a +
      2 * (a * q ^ 3 - q ^ 2 / a) * (P q a * P q (-a)) := by
  have hm : -(q ^ 2 * a) = (-a) * q ^ 2 := by ring
  unfold D
  rw [hm, mul_comm (q ^ 2) a,
    P_shift2 q (-a) hq hq0 (neg_ne_zero.mpr ha), P_shift2 q a hq hq0 ha,
    SC_shift2 q a hq hq0 ha, SC_shift2 q (-a) hq hq0 (neg_ne_zero.mpr ha)]
  generalize P q a = p
  generalize P q (-a) = m
  generalize SC q a = s
  generalize SC q (-a) = t
  simp only [neg_sq]
  field_simp [ha, hq0] <;> ring

set_option maxHeartbeats 1000000 in
private theorem H_period (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    H q (q ^ 2 * a) = H q a := by
  have h4 := disk_pow q hq 4 (by decide)
  have h40 := pow_ne_zero 4 hq0
  have hx : X q a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) hq0)
  have hxx : X q (q ^ 2 * a) = X q a * q ^ 4 := by unfold X; ring
  have hm : -(q ^ 2 * a) = (-a) * q ^ 2 := by ring
  unfold H
  rw [D_shift q a hq hq0 ha, hxx,
    P_shift _ _ h4 h40 hx, GC_shift _ _ h4 h40 hx,
    hm, mul_comm (q ^ 2) a,
    P_shift2 q a hq hq0 ha, P_shift2 q (-a) hq hq0 (neg_ne_zero.mpr ha)]
  generalize D q a = d
  generalize P q a = p
  generalize P q (-a) = m
  generalize P (q ^ 4) (X q a) = u
  generalize GC (q ^ 4) (X q a) = g
  unfold X
  simp only [neg_sq, neg_inv, neg_neg]
  field_simp [ha, hq0] <;> ring

private theorem H_value (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    H q 1 = E (q ^ 4) * ip (-q) (q ^ 2) ^ 2 := by
  have h2 := disk_pow q hq 2 (by decide)
  have hs : SC q 1 = E q := by
    rw [SC_GC q 1 hq one_ne_zero, P_one q hq, GC_one q hq]
    ring
  have hp : P q (-1) = 2 * ip (-q) q ^ 2 := by
    unfold P
    rw [div_neg, div_one, head q (-1) hq]
    simp only [neg_one_mul]
    ring
  have h4p : P (q ^ 4) (-q) = ip (-q) (q ^ 2) := by
    unfold P
    rw [show q ^ 4 / (-q) = -(q ^ 3) by field_simp [hq0] <;> ring]
    have h := qPochhammerInfinity_even_odd (-q) (q ^ 2) h2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (-q) * q ^ 2 = -(q ^ 3) by ring] at h
    exact h.symm
  have hE1 : E q * ip (-q) q = E (q ^ 2) :=
    qPochhammerInfinity_mul_neg q q hq
  have hE2 : E (q ^ 2) * ip (-(q ^ 2)) (q ^ 2) = E (q ^ 4) := by
    unfold E
    have h := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) h2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    exact h
  have hf : ip (-q) q = ip (-q) (q ^ 2) * ip (-(q ^ 2)) (q ^ 2) := by
    simpa only [show (-q) * q = -(q ^ 2) by ring] using
      qPochhammerInfinity_even_odd (-q) q hq
  unfold H D
  rw [show X q 1 = -q by unfold X; ring, hs, P_one q hq, hp, h4p]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, mul_one]
  calc
    _ = ip (-q) (q ^ 2) * ip (-q) q * (E q * ip (-q) q) := by ring
    _ = ip (-q) (q ^ 2) ^ 2 * (E (q ^ 2) * ip (-(q ^ 2)) (q ^ 2)) := by
      rw [hE1, hf]
      ring
    _ = _ := by rw [hE2]; ring

private theorem H_constant (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    H q a = E (q ^ 4) * ip (-q) (q ^ 2) ^ 2 := by
  obtain ⟨c, hc⟩ :=
    RNotes.PartIII.Chapter02.Entry_2_1_2.GDup.qperiodic_holomorphic_const212
      (q ^ 2) (disk_pow q hq 2 (by decide)) (pow_ne_zero 2 hq0) (H q)
      (fun z hz => H_diff q z hq hq0 hz) (fun z hz => H_period q z hq hq0 hz)
  calc
    H q a = c := hc a ha
    _ = H q 1 := (hc 1 one_ne_zero).symm
    _ = _ := H_value q hq hq0

private theorem theta_eq (x y : ℂ) : theta x y = ramanujanTheta x y := by
  unfold theta ramanujanTheta
  apply tsum_congr
  intro n
  change x ^ thetaForwardInteger n * y ^ thetaBackwardInteger n =
    x ^ thetaForwardExponent n * y ^ thetaBackwardExponent n
  rw [← thetaForwardExponent_cast, ← thetaBackwardExponent_cast]
  simp only [zpow_natCast]

private theorem phi_eq (x : ℂ) : phi x = ramanujanTheta x x := by
  unfold phi ramanujanTheta
  apply tsum_congr
  intro n
  have h1 : 2 * thetaForwardInteger n = n * (n + 1) := by
    unfold thetaForwardInteger
    rw [mul_comm]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
  have h2 : 2 * thetaBackwardInteger n = n * (n - 1) := by
    unfold thetaBackwardInteger
    rw [mul_comm]
    have hd : (2 : ℤ) ∣ n * (n - 1) := by
      convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> ring
    exact Int.ediv_mul_cancel hd
  have he : n ^ 2 = ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) := by
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith
  unfold ramanujanThetaTerm
  rw [he, zpow_natCast, pow_add]

private theorem theta_swap (x y : ℂ) : ramanujanTheta x y = ramanujanTheta y x := by
  unfold ramanujanTheta
  rw [← (Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm x y)]
  apply tsum_congr
  intro n
  exact ramanujanThetaTerm_swap_neg x y n

private theorem phi_product44 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi q = E (q ^ 2) * ip (-q) (q ^ 2) ^ 2 := by
  have h2 := disk_pow q hq 2 (by decide)
  rw [phi_eq, ramanujanTheta_eq_thetaProduct q q hq0 hq0
    (by rw [← pow_two]; exact h2)]
  unfold ramanujanThetaProduct E
  rw [← pow_two q]
  ring

private theorem theta_value (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    theta (-(a ^ 2 * q ^ 2)) (-(1 / a ^ 2)) =
      -(a ^ 2)⁻¹ * (P q a * P q (-a)) * E (q ^ 2) := by
  have h2 := disk_pow q hq 2 (by decide)
  have hprod : -(a ^ 2 * q ^ 2) * -(1 / a ^ 2) = q ^ 2 := by
    field_simp [ha] <;> ring
  have ha2 := pow_ne_zero 2 ha
  calc
    _ = P (q ^ 2) (a ^ 2 * q ^ 2) * E (q ^ 2) := by
      rw [theta_eq, ramanujanTheta_eq_thetaProduct _ _
        (neg_ne_zero.mpr (mul_ne_zero ha2 (pow_ne_zero 2 hq0)))
        (neg_ne_zero.mpr (div_ne_zero one_ne_zero ha2))
        (by rw [hprod]; exact h2)]
      unfold ramanujanThetaProduct P E
      rw [hprod, neg_neg, neg_neg,
        show q ^ 2 / (a ^ 2 * q ^ 2) = 1 / a ^ 2 by field_simp [ha, hq0]]
    _ = _ := by
      rw [P_shift (q ^ 2) (a ^ 2) h2 (pow_ne_zero 2 hq0) ha2,
        ← P_mul_neg q a hq]

private theorem P_X_ne (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hd : ∀ k : ℕ, 1+a^2*q^(4*k+1) ≠ 0 ∧ 1+q^(4*k+3)/a^2 ≠ 0) :
    P (q ^ 4) (X q a) ≠ 0 := by
  have h4 := disk_pow q hq 4 (by decide)
  unfold P
  rw [X_div q a hq0 ha, X]
  apply mul_ne_zero
  · apply qPochhammerInfinity_ne_zero _ _ h4
    intro k
    have he : (a^2*q)*(q^4)^k = a^2*q^(4*k+1) := by
      rw [← pow_mul, pow_succ]
      ring
    simpa only [qPochhammerFactor, neg_mul, sub_neg_eq_add, he] using (hd k).1
  · apply qPochhammerInfinity_ne_zero _ _ h4
    intro k
    have he : (q^3/a^2)*(q^4)^k = q^(4*k+3)/a^2 := by
      rw [← pow_mul, pow_add q (4*k) 3]
      ring
    simpa only [qPochhammerFactor, neg_mul, sub_neg_eq_add, he] using (hd k).2

private theorem G_literal (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    q * G (q ^ 4) (X q a) =
      ∑' n : ℕ, q ^ ((2*n+1)^2) /
        (fp (-(a^2*q)) (q^4) (n+1) * fp (-(q^3/a^2)) (q^4) (n+1)) := by
  unfold G
  rw [X_div q a hq0 ha, X, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : q * (q^4)^(n^2+n) = q^((2*n+1)^2) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    ring
  rw [← mul_div_assoc, he]

private theorem zero_case (a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_4 0 a := by
  unfold RNotes.PartI.Chapter12.entry_12_4_4
  rintro ⟨_, ha, hd, _⟩
  have hp : 1+a ≠ 0 := by simpa using (hd 0).1
  have hm : 1-a ≠ 0 := by simpa using (hd 0).2.1
  have hphi : phi 0 = 1 := by rw [phi_eq, ramanujanTheta_right_zero]; simp
  have ht : theta 0 (-(1 / a^2)) = 1 - 1 / a^2 := by
    rw [theta_eq, theta_swap, ramanujanTheta_right_zero]
    ring
  have hE : RNotes.PartI.Chapter12.pinf 0 0 = 1 := by
    change ip 0 0 = 1
    simp [qPochhammerInfinity, qPochhammerFactor]
  have hs (x : ℂ) : (∑' n : ℕ, (0 : ℂ)^(n^2) /
      (fp x 0 (n+1) * fp 0 0 n)) = 1 / (1-x) := by
    rw [tsum_eq_sum (s := {0})]
    · simp [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]
    · intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow (pow_ne_zero 2 hn0)]
  have ho : (∑' n : ℕ, (0 : ℂ)^((2*n+1)^2) /
      (fp 0 0 (n+1) * fp 0 0 (n+1))) = 0 := by
    calc
      _ = ∑' _ : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        have hn : (2*n+1 : ℕ) ≠ 0 := by omega
        simp [zero_pow (pow_ne_zero 2 hn)]
      _ = 0 := tsum_zero
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0), zero_pow (by decide : (4 : ℕ) ≠ 0),
    mul_zero, zero_div, neg_zero]
  rw [hs (-a), hs a, ho, hE, hphi, ht]
  simp only [sub_neg_eq_add, mul_zero, zero_add, one_mul, mul_one]
  have hmul : a * (1 - 1/a^2) = -((1-a)*(1+a))/a := by
    field_simp [ha] <;> ring
  have hn : -((1-a)*(1+a))/a ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hm hp)) ha
  rw [hmul]
  apply (eq_div_iff hn).2
  field_simp [ha, hp, hm] <;> ring

set_option maxHeartbeats 1500000 in
/-- Entry 12.4.4: `entry_12_4_4` holds for all parameters. -/
theorem entry_12_4_4 (q a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_4 q a := by
  by_cases hq0 : q = 0
  · subst q
    exact zero_case a
  unfold RNotes.PartI.Chapter12.entry_12_4_4
  rintro ⟨hq, ha, hden, ht⟩
  change ‖q‖ < 1 at hq
  have h4 := disk_pow q hq 4 (by decide)
  have htheta := theta_value q a hq hq0 ha
  have hprod : P q a * P q (-a) ≠ 0 := by
    intro hz
    apply ht
    rw [htheta, hz, mul_zero, zero_mul]
  have hp : P q a ≠ 0 := by
    intro hz
    apply hprod
    rw [hz, zero_mul]
  have hm : P q (-a) ≠ 0 := by
    intro hz
    apply hprod
    rw [hz, mul_zero]
  have hpx : P (q ^ 4) (X q a) ≠ 0 :=
    P_X_ne q a hq hq0 ha (fun k => (hden k).2.2.2.2)
  have hconst := H_constant q a hq hq0 ha
  have hphi := phi_product44 q hq hq0
  have hmain :
      ((1/2) * S q (-a) - (1/2) * S q a - a*q*G (q^4) (X q a)) *
        (a * P (q^4) (X q a) * theta (-(a^2*q^2)) (-(1/a^2))) =
        E (q^4) * phi q := by
    calc
      _ = H q a * E (q^2) := by
        rw [htheta]
        unfold H D
        rw [SC_eq q a hq hp, SC_eq q (-a) hq hm, GC_eq _ _ h4 hpx]
        generalize P q a = p
        generalize P q (-a) = m
        generalize P (q^4) (X q a) = u
        generalize S q a = s
        generalize S q (-a) = t
        generalize G (q^4) (X q a) = g
        generalize E (q^2) = e
        field_simp [ha] <;> ring
      _ = _ := by rw [hconst, hphi]; ring
  have hdn : a * P (q^4) (X q a) * theta (-(a^2*q^2)) (-(1/a^2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hpx) ht
  have hf := (eq_div_iff hdn).2 hmain
  have hS : S q (-a) = (∑' n : ℕ, q^(n^2) /
      (fp (-a) q (n+1) * fp (-(q/a)) q n)) := by
    unfold S
    rw [div_neg]
  have hG : a*q*G (q^4) (X q a) =
      a * (∑' n : ℕ, q^((2*n+1)^2) /
        (fp (-(a^2*q)) (q^4) (n+1) * fp (-(q^3/a^2)) (q^4) (n+1))) := by
    rw [mul_assoc, G_literal q a hq0 ha]
  rw [hS, hG] at hf
  unfold S E P at hf
  rw [X_div q a hq0 ha, X] at hf
  rw [← mul_assoc a (ip (-(a^2*q)) (q^4)) (ip (-(q^3/a^2)) (q^4))] at hf
  have hfinal := sub_eq_iff_eq_add.mp hf
  exact hfinal.trans (add_comm _ _)

end

end RNotes.PartI.Chapter12.Entry_12_4_4


