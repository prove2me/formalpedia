-- Prove2me | Definitions.hex_84.hex_45.Def_RNotes_PartI_Chapter12_Entry_12_5_3
-- name    : RNotes_PartI_Chapter12_Entry_12_5_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:51:45.819952+00:00
-- url     : https://prove2.me/theorems/8445a3b4-37ca-5802-b28b-259025df1eba
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_5_3
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_5_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 54 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_5_3 of the rnote repository at 10f18208.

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
# Part I, Entry 12.5.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.5.3.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_5_3` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_5_3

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

private theorem GC_shift2 (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    GC b (x * b ^ 2) =
      (-(x * b + 1) * x⁻¹ + (x * b) ^ 2 * (x + 1)) * P b x +
        ((x * b) ^ 2 * x ^ 2) * GC b x := by
  rw [show x * b ^ 2 = (x * b) * b by ring,
    GC_shift b (x * b) hb hb0 (mul_ne_zero hx hb0),
    GC_shift b x hb hb0 hx, P_shift b x hb hb0 hx]
  ring

private def X (q a : ℂ) : ℂ := -(a * q)
private def Z (a : ℂ) : ℂ := -(a ^ 2)
private def Y (q a : ℂ) : ℂ := -(a ^ 2 * q ^ 4)

private def H (q a : ℂ) : ℂ :=
  P (q ^ 2) (X q a) * P (q ^ 8) (Y q a) * SC (q ^ 8) (Z a) -
    (q / a) * P (q ^ 8) (Z a) * P (q ^ 8) (Y q a) * GC (q ^ 2) (X q a) -
    (q ^ 3 / a) * P (q ^ 2) (X q a) * P (q ^ 8) (Z a) * GC (q ^ 8) (Y q a)

private theorem H_diff (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    DifferentiableAt ℂ (H q) a := by
  have h2 := disk_pow q hq 2 (by decide)
  have h8 := disk_pow q hq 8 (by decide)
  have hx : X q a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hq0)
  have hz : Z a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  have hy : Y q a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 4 hq0))
  have dx : DifferentiableAt ℂ (X q) a := by unfold X; fun_prop
  have dz : DifferentiableAt ℂ Z a := by unfold Z; fun_prop
  have dy : DifferentiableAt ℂ (Y q) a := by unfold Y; fun_prop
  have px := (P_diff (q ^ 2) h2 (X q a) hx).comp a dx
  have pz := (P_diff (q ^ 8) h8 (Z a) hz).comp a dz
  have py := (P_diff (q ^ 8) h8 (Y q a) hy).comp a dy
  have ds : DifferentiableAt ℂ (SC (q ^ 8)) (Z a) :=
    clear_diff (q ^ 8) h8 (fun n => n ^ 2) (fun n => n + 1) id square_ge _ hz
  have dg1 : DifferentiableAt ℂ (GC (q ^ 2)) (X q a) :=
    clear_diff (q ^ 2) h2 (fun n => n ^ 2 + n)
      (fun n => n + 1) (fun n => n + 1) (fun n => by
        change n ≤ n ^ 2 + n
        exact (square_ge n).trans (by omega)) _ hx
  have dg2 : DifferentiableAt ℂ (GC (q ^ 8)) (Y q a) :=
    clear_diff (q ^ 8) h8 (fun n => n ^ 2 + n)
      (fun n => n + 1) (fun n => n + 1) (fun n => by
        change n ≤ n ^ 2 + n
        exact (square_ge n).trans (by omega)) _ hy
  unfold H
  exact (((px.mul py).mul (ds.comp a dz)).sub
    ((((div_diff q a ha).mul pz).mul py).mul (dg1.comp a dx))).sub
    ((((div_diff (q ^ 3) a ha).mul px).mul pz).mul (dg2.comp a dy))

private theorem H_period (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    H q (q ^ 4 * a) = H q a := by
  have h2 := disk_pow q hq 2 (by decide)
  have h8 := disk_pow q hq 8 (by decide)
  have h20 := pow_ne_zero 2 hq0
  have h80 := pow_ne_zero 8 hq0
  have hx : X q a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hq0)
  have hz : Z a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  have hy : Y q a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 4 hq0))
  have hx' : X q (q ^ 4 * a) = X q a * (q ^ 2) ^ 2 := by unfold X; ring
  have hz' : Z (q ^ 4 * a) = Z a * q ^ 8 := by unfold Z; ring
  have hy' : Y q (q ^ 4 * a) = Y q a * q ^ 8 := by unfold Y; ring
  unfold H
  rw [hx', hz', hy', P_shift2 _ _ h2 h20 hx,
    P_shift _ _ h8 h80 hz, P_shift _ _ h8 h80 hy,
    SC_shift _ _ h8 h80 hz, GC_shift2 _ _ h2 h20 hx, GC_shift _ _ h8 h80 hy]
  generalize P (q ^ 2) (X q a) = p
  generalize P (q ^ 8) (Z a) = t
  generalize P (q ^ 8) (Y q a) = u
  generalize SC (q ^ 8) (Z a) = s
  generalize GC (q ^ 2) (X q a) = g
  generalize GC (q ^ 8) (Y q a) = k
  unfold X Z Y
  field_simp [ha, hq0] <;> ring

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

private theorem P_even (b x : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hx : x ≠ 0) :
    P b x = P (b ^ 2) x * P (b ^ 2) (x * b) := by
  unfold P
  have h1 : ip x b = ip x (b ^ 2) * ip (x * b) (b ^ 2) :=
    qPochhammerInfinity_even_odd x b hb
  have h2 : ip (b / x) b =
      ip (b / x) (b ^ 2) * ip (b / x * b) (b ^ 2) :=
    qPochhammerInfinity_even_odd (b / x) b hb
  rw [h1, h2, show b ^ 2 / (x * b) = b / x by field_simp [hb0, hx] <;> ring,
    show b ^ 2 / x = b / x * b by ring]
  ring

private theorem H_value (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    H q (-q⁻¹) = E (q ^ 2) * ip (-(q ^ 2)) (q ^ 4) ^ 2 := by
  have h2 := disk_pow q hq 2 (by decide)
  have h4 := disk_pow q hq 4 (by decide)
  have hx : X q (-q⁻¹) = 1 := by unfold X; field_simp [hq0] <;> ring
  have hz : Z (-q⁻¹) = -((q ^ 2)⁻¹) := by unfold Z; field_simp [hq0] <;> ring
  have hy : Y q (-q⁻¹) = -(q ^ 2) := by unfold Y; field_simp [hq0] <;> ring
  have hzy : Z (-q⁻¹) * q ^ 4 = Y q (-q⁻¹) := by unfold Z Y; ring
  have hz0 : Z (-q⁻¹) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (neg_ne_zero.mpr (inv_ne_zero hq0)))
  have he := P_even (q ^ 4) (Z (-q⁻¹)) h4 (pow_ne_zero 4 hq0) hz0
  rw [hzy, show (q ^ 4) ^ 2 = q ^ 8 by ring] at he
  have hp := P_shift (q ^ 4) (Z (-q⁻¹)) h4 (pow_ne_zero 4 hq0) hz0
  rw [hzy, he, hz] at hp
  have hp' : P (q ^ 4) (Y q (-q⁻¹)) =
      ip (-(q ^ 2)) (q ^ 4) ^ 2 := by
    rw [hy, P, show q ^ 4 / (-(q ^ 2)) = -(q ^ 2) by field_simp [hq0] <;> ring]
    ring
  have hprod : q ^ 2 * (P (q ^ 8) (Z (-q⁻¹)) * P (q ^ 8) (Y q (-q⁻¹))) =
      ip (-(q ^ 2)) (q ^ 4) ^ 2 := by
    rw [hp'] at hp
    rw [hz]
    simpa only [neg_inv, inv_inv, neg_neg] using hp.symm
  unfold H
  rw [hx, P_one _ h2, GC_one _ h2, show q / (-q⁻¹) = -(q ^ 2) by
    field_simp [hq0] <;> ring]
  simp only [zero_mul, mul_zero, zero_sub, sub_zero]
  calc
    _ = E (q ^ 2) * (q ^ 2 * (P (q ^ 8) (Z (-q⁻¹)) * P (q ^ 8) (Y q (-q⁻¹)))) := by ring
    _ = _ := by rw [hprod]

private theorem H_constant (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    H q a = E (q ^ 2) * ip (-(q ^ 2)) (q ^ 4) ^ 2 := by
  obtain ⟨c, hc⟩ :=
    RNotes.PartIII.Chapter02.Entry_2_1_2.GDup.qperiodic_holomorphic_const212
      (q ^ 4) (disk_pow q hq 4 (by decide)) (pow_ne_zero 4 hq0) (H q)
      (fun z hz => H_diff q z hq hq0 hz) (fun z hz => H_period q z hq hq0 hz)
  calc
    H q a = c := hc a ha
    _ = H q (-q⁻¹) := (hc _ (neg_ne_zero.mpr (inv_ne_zero hq0))).symm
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
      convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl) <;> ring
    exact Int.ediv_mul_cancel hd
  have he : n ^ 2 = ((thetaForwardExponent n + thetaBackwardExponent n : ℕ) : ℤ) := by
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith
  unfold ramanujanThetaTerm
  rw [he, zpow_natCast, pow_add]

private theorem phi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi (-(q ^ 4)) = E (q ^ 2) * ip (-(q ^ 2)) (q ^ 4) := by
  have h4 := disk_pow q hq 4 (by decide)
  have h8 := disk_pow q hq 8 (by decide)
  have ht : phi (-(q ^ 4)) = ip (q ^ 4) (q ^ 8) ^ 2 * ip (q ^ 8) (q ^ 8) := by
    rw [phi_eq, ramanujanTheta_eq_thetaProduct _ _
      (neg_ne_zero.mpr (pow_ne_zero 4 hq0)) (neg_ne_zero.mpr (pow_ne_zero 4 hq0))
      (by rw [show -(q ^ 4) * -(q ^ 4) = q ^ 8 by ring]; exact h8)]
    unfold ramanujanThetaProduct
    rw [show -(q ^ 4) * -(q ^ 4) = q ^ 8 by ring, neg_neg]
    ring
  have h2 := disk_pow q hq 2 (by decide)
  have hE2 : E (q ^ 2) = ip (q ^ 2) (q ^ 4) * E (q ^ 4) := by
    unfold E
    have h := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) h2
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] using h
  have hE4 : E (q ^ 4) = ip (q ^ 4) (q ^ 8) * ip (q ^ 8) (q ^ 8) := by
    unfold E
    have h := qPochhammerInfinity_even_odd (q ^ 4) (q ^ 4) h4
    simpa only [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 4 * q ^ 4 = q ^ 8 by ring] using h
  have hm : ip (q ^ 2) (q ^ 4) * ip (-(q ^ 2)) (q ^ 4) = ip (q ^ 4) (q ^ 8) := by
    have h := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 4) h4
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring] at h
    exact h
  rw [ht, hE2]
  calc
    _ = ip (q ^ 4) (q ^ 8) * E (q ^ 4) := by rw [hE4]; ring
    _ = _ := by rw [← hm]; ring

private theorem theta_X (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    theta (a * q) (q / a) = P (q ^ 2) (X q a) * E (q ^ 2) := by
  have hp : (a * q) * (q / a) = q ^ 2 := by field_simp [ha] <;> ring
  rw [theta_eq, ramanujanTheta_eq_thetaProduct _ _ (mul_ne_zero ha hq0)
    (div_ne_zero hq0 ha) (by rw [hp]; exact disk_pow q hq 2 (by decide))]
  unfold ramanujanThetaProduct P X E
  rw [hp, show q ^ 2 / (-(a * q)) = -(q / a) by field_simp [ha, hq0] <;> ring]

private theorem theta_Y (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    theta (a ^ 2 * q ^ 4) (1 / a ^ 2) =
      P (q ^ 8) (Z a) * P (q ^ 8) (Y q a) * E (q ^ 4) / a ^ 2 := by
  have h4 := disk_pow q hq 4 (by decide)
  have hp : (a ^ 2 * q ^ 4) * (1 / a ^ 2) = q ^ 4 := by field_simp [ha]
  have hzy : Z a * q ^ 4 = Y q a := by unfold Z Y; ring
  have hz : Z a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  have hshift := P_shift (q ^ 4) (Z a) h4 (pow_ne_zero 4 hq0) hz
  have he := P_even (q ^ 4) (Z a) h4 (pow_ne_zero 4 hq0) hz
  rw [hzy, show (q ^ 4) ^ 2 = q ^ 8 by ring] at he
  rw [hzy, he] at hshift
  calc
    theta (a ^ 2 * q ^ 4) (1 / a ^ 2) = P (q ^ 4) (Y q a) * E (q ^ 4) := by
      rw [theta_eq, ramanujanTheta_eq_thetaProduct _ _
        (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 4 hq0))
        (div_ne_zero one_ne_zero (pow_ne_zero 2 ha)) (by rw [hp]; exact h4)]
      unfold ramanujanThetaProduct P Y E
      rw [hp, show q ^ 4 / (-(a ^ 2 * q ^ 4)) = -(1 / a ^ 2) by
        field_simp [ha, hq0] <;> ring]
    _ = _ := by rw [hshift]; unfold Z; simp only [neg_inv, neg_neg, div_eq_mul_inv]; ring

private theorem theta_swap (x y : ℂ) : ramanujanTheta x y = ramanujanTheta y x := by
  unfold ramanujanTheta
  rw [← (Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm x y)]
  apply tsum_congr
  intro n
  exact ramanujanThetaTerm_swap_neg x y n

private theorem zero_case (a r : ℂ) : RNotes.PartI.Chapter12.entry_12_5_3 0 a r := by
  unfold RNotes.PartI.Chapter12.entry_12_5_3
  rintro ⟨_, ha, hr, hden, _, _⟩
  have hr0 : r = 0 := by
    by_contra h
    exact pow_ne_zero 2 h hr
  subst r
  have hden0 : 1 + a ^ 2 ≠ 0 := by simpa using (hden 0).1
  have ht1 : theta 0 0 = 1 := by rw [theta_eq, ramanujanTheta_right_zero]; simp
  have ht2 : theta 0 (1 / a ^ 2) = 1 + 1 / a ^ 2 := by
    rw [theta_eq, theta_swap, ramanujanTheta_right_zero]
  have hphi : phi 0 = 1 := by rw [phi_eq, ramanujanTheta_right_zero]; simp
  have hE : ip 0 0 = 1 := by simp [qPochhammerInfinity, qPochhammerFactor]
  have hs : (∑' n : ℕ, (0 : ℂ) ^ (8 * n ^ 2) /
      (fp (-(a ^ 2)) 0 (n + 1) * fp 0 0 n)) = 1 / (1 + a ^ 2) := by
    rw [tsum_eq_sum (s := {0})]
    · simp [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]
    · intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      have he : 8 * n ^ 2 ≠ 0 := mul_ne_zero (by decide : (8 : ℕ) ≠ 0) (pow_ne_zero 2 hn0)
      simp [zero_pow he]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), zero_pow (by decide : (8 : ℕ) ≠ 0),
    mul_zero, zero_mul, zero_div, neg_zero, zero_add]
  change a * (∑' n : ℕ, (0 : ℂ) ^ (8 * n ^ 2) /
      (fp (-(a ^ 2)) 0 (n + 1) * fp 0 0 n)) =
    phi 0 ^ 2 * ip 0 0 / (a * theta 0 0 * theta 0 (1 / a ^ 2))
  rw [hs, ht1, ht2, hphi, hE]
  simp only [one_pow, one_mul, mul_one]
  rw [show a * (1 + 1 / a ^ 2) = (1 + a ^ 2) / a by field_simp [ha] <;> ring]
  field_simp [ha, hden0] <;> ring

private theorem S_literal (q a : ℂ) :
    S (q ^ 8) (Z a) =
      ∑' n : ℕ, q ^ (8 * n ^ 2) /
        (fp (-(a ^ 2)) (q ^ 8) (n + 1) * fp (-(q ^ 8 / a ^ 2)) (q ^ 8) n) := by
  unfold S Z
  rw [div_neg]
  apply tsum_congr
  intro n
  rw [← pow_mul]

private theorem G_literal1 (q a r : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) (hr : r ^ 2 = q) :
    r * (∑' n : ℕ, r ^ ((2 * n + 1) ^ 2) /
      (fp (-(a * q)) (q ^ 2) (n + 1) * fp (-(q / a)) (q ^ 2) (n + 1))) =
      q * G (q ^ 2) (X q a) := by
  unfold G X
  rw [show q ^ 2 / (-(a * q)) = -(q / a) by field_simp [ha, hq0] <;> ring,
    ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : r * r ^ ((2 * n + 1) ^ 2) = q * (q ^ 2) ^ (n ^ 2 + n) := by
    calc
      _ = r ^ ((2 * n + 1) ^ 2 + 1) := (pow_succ' _ _).symm
      _ = (r ^ 2) ^ (2 * (n ^ 2 + n) + 1) := by rw [← pow_mul] <;> congr 1 <;> ring
      _ = _ := by rw [hr, pow_succ', pow_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, he]

private theorem G_literal2 (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    q * (∑' n : ℕ, q ^ (2 * (2 * n + 1) ^ 2) /
      (fp (-(a ^ 2 * q ^ 4)) (q ^ 8) (n + 1) * fp (-(q ^ 4 / a ^ 2)) (q ^ 8) (n + 1))) =
      q ^ 3 * G (q ^ 8) (Y q a) := by
  unfold G Y
  rw [show q ^ 8 / (-(a ^ 2 * q ^ 4)) = -(q ^ 4 / a ^ 2) by
    field_simp [ha, hq0] <;> ring, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : q * q ^ (2 * (2 * n + 1) ^ 2) = q ^ 3 * (q ^ 8) ^ (n ^ 2 + n) := by
    rw [← pow_succ', ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← mul_div_assoc, ← mul_div_assoc, he]


/-- Entry 12.5.3: `entry_12_5_3` holds for all parameters. -/
theorem entry_12_5_3 (q a r : ℂ) : RNotes.PartI.Chapter12.entry_12_5_3 q a r := by
  by_cases hq0 : q = 0
  · subst q
    exact zero_case a r
  unfold RNotes.PartI.Chapter12.entry_12_5_3
  rintro ⟨hq, ha, hr, hden, ht1, ht2⟩
  change ‖q‖ < 1 at hq
  have h2 := disk_pow q hq 2 (by decide)
  have h8 := disk_pow q hq 8 (by decide)
  have hx := theta_X q a hq hq0 ha
  have hy := theta_Y q a hq hq0 ha
  have hpx : P (q ^ 2) (X q a) ≠ 0 := by
    intro h
    apply ht1
    rw [hx, h, zero_mul]
  have hpz : P (q ^ 8) (Z a) ≠ 0 := by
    intro h
    apply ht2
    rw [hy, h, zero_mul, zero_mul, zero_div]
  have hpy : P (q ^ 8) (Y q a) ≠ 0 := by
    intro h
    apply ht2
    rw [hy, h, mul_zero, zero_mul, zero_div]
  have hp := phi_product q hq hq0
  have hh := H_constant q a hq hq0 ha
  have hmain :
      (a * S (q ^ 8) (Z a) - q * G (q ^ 2) (X q a) - q ^ 3 * G (q ^ 8) (Y q a)) *
        (a * theta (a * q) (q / a) * theta (a ^ 2 * q ^ 4) (1 / a ^ 2)) =
      phi (-(q ^ 4)) ^ 2 * E (q ^ 4) := by
    calc
      _ = H q a * E (q ^ 2) * E (q ^ 4) := by
        rw [hx, hy]
        unfold H
        rw [SC_eq _ _ h8 hpz, GC_eq _ _ h2 hpx, GC_eq _ _ h8 hpy]
        field_simp [ha] <;> ring
      _ = _ := by rw [hh, hp]; ring
  have hd : a * theta (a * q) (q / a) * theta (a ^ 2 * q ^ 4) (1 / a ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha ht1) ht2
  have hfinal := (eq_div_iff hd).2 hmain
  rw [S_literal q a, ← G_literal1 q a r hq0 ha hr, ← G_literal2 q a hq0 ha] at hfinal
  unfold E at hfinal
  linear_combination hfinal

end

end RNotes.PartI.Chapter12.Entry_12_5_3


