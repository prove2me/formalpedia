-- Prove2me | Definitions.hex_a0.hex_bb.Def_RNotes_PartI_Chapter12_Entry_12_4_2
-- name    : RNotes_PartI_Chapter12_Entry_12_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:56:04.775218+00:00
-- url     : https://prove2.me/theorems/a0bbbc01-d8fa-5929-86c8-806be43e9b27
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_4_2
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 61 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_4_2 of the rnote repository at 10f18208.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_7b.hex_03.Def_RNotes_PartI_Chapter12_Entry_12_2_1
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
import Definitions.hex_35.hex_1f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.4.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.4.2.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_4_2` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_4_2

open RNotes RNotes.PartI.Chapter12
open Filter
open scoped Topology BigOperators
open RNotes.PartII.Chapter06.ClearedSeed637

noncomputable section

private abbrev Q (q : ℂ) : ℂ := q ^ 2
private abbrev poch (a b : ℂ) (n : ℕ) : ℂ := Upstream.finiteQPoch a b n

private theorem squareDisk (q : ℂ) (hq : ‖q‖ < 1) : ‖Q q‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem square_ge (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
    simpa [pow_two] using h

private theorem product_head (x b : ℂ) (hb : ‖b‖ < 1) :
    pinf x b = (1 - x) * pinf (x * b) b := by
  have h := qPochhammerInfinity_eq_finite_mul_shift x b hb 1
  simpa [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero] using h

private theorem product_one_zero (b : ℂ) (hb : ‖b‖ < 1) :
    pinf 1 b = 0 := by
  rw [product_head 1 b hb]
  simp

private theorem plus_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1 + q ^ (n + 1) ≠ 0 := by
  intro h
  have he : q ^ (n + 1) = -1 := by linear_combination h
  have ht : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [he, norm_neg, norm_one] at ht
  exact (lt_irrefl _) ht

private def bTerm (q c : ℂ) (n : ℕ) : ℂ :=
  thetaNatTerm c q (n + 1) / (1 + q ^ (n + 1))

private def bSeries (q c : ℂ) : ℂ := ∑' n : ℕ, bTerm q c n

private def B (q a : ℂ) : ℂ :=
  1 / 2 + bSeries q (a * q) + bSeries q (a⁻¹ * q)

private def J (q a : ℂ) : ℂ :=
  pinf (-a) q * pinf (-(q / a)) q * pinf q q

private theorem bTerm_formula (q c : ℂ) (n : ℕ) :
    bTerm q (c * q) n =
      c ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        (1 + q ^ (n + 1)) := by
  unfold bTerm thetaNatTerm
  rw [mul_pow, mul_assoc, ← pow_add,
    Nat.add_comm (n + 1) (Nat.choose (n + 1) 2),
    ← forward_triangular_eq_choose_add]

private theorem inv_plus_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(1 + q ^ (n + 1))⁻¹‖ ≤ C := by
  have hp : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  have hd : Tendsto (fun n : ℕ => 1 + q ^ (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hp
  have hi := hd.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hi).exists_norm_le
  exact ⟨C, (norm_nonneg _).trans (hC _ ⟨0, rfl⟩),
    fun n => hC _ ⟨n, rfl⟩⟩

private theorem b_summable (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable (bTerm q c) := by
  obtain ⟨C, hC, hbd⟩ := inv_plus_bound q hq
  have ht : Summable (fun n : ℕ => ‖thetaNatTerm c q (n + 1)‖) :=
    ((summable_nat_add_iff 1).2 (summable_thetaNatTerm c q hq)).norm
  apply Summable.of_norm_bounded (g := fun n => C * ‖thetaNatTerm c q (n + 1)‖)
    (ht.mul_left C)
  intro n
  rw [bTerm, div_eq_mul_inv, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbd n) (norm_nonneg _)

private theorem bSeries_add (q c : ℂ) (hq : ‖q‖ < 1) :
    bSeries q (c * q) + bSeries q c =
      ∑' n : ℕ, thetaNatTerm c q (n + 1) := by
  unfold bSeries
  rw [← (b_summable q (c * q) hq).tsum_add (b_summable q c hq)]
  apply tsum_congr
  intro n
  have hpow : thetaNatTerm (c * q) q (n + 1) =
      thetaNatTerm c q (n + 1) * q ^ (n + 1) := by
    simp only [thetaNatTerm, mul_pow]
    ring
  simp only [bTerm, hpow]
  field_simp [plus_ne q hq n] <;> ring

private theorem theta_halves (x y q : ℂ) (hxy : x * y = q) (hq : ‖q‖ < 1) :
    ramanujanTheta x y =
      1 + (∑' n : ℕ, thetaNatTerm x q (n + 1)) +
        ∑' n : ℕ, thetaNatTerm y q (n + 1) := by
  have hp := summable_thetaNatTerm x q hq
  have hn : Summable (fun n : ℕ => thetaNatTerm y q (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_thetaNatTerm y q hq)
  have hrec : ramanujanThetaTerm x y =
      Int.rec (motive := fun _ => ℂ) (thetaNatTerm x q)
        (fun n => thetaNatTerm y q (n + 1)) := by
    funext j
    cases j with
    | ofNat n =>
      exact (ramanujanThetaTerm_natCast x y n).trans (by rw [hxy])
    | negSucc n =>
      first | exact ramanujanThetaTerm_neg_natCast x y (n + 1)
            | (have hsimpa_aux := ramanujanThetaTerm_neg_natCast x y (n + 1); simp only [Int.negSucc_eq, hxy] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := ramanujanThetaTerm_neg_natCast x y (n + 1); simp only [Int.negSucc_eq, hxy] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq, hxy] using ramanujanThetaTerm_neg_natCast x y (n + 1))
            | (delta hxy; simpa only [Int.negSucc_eq, hxy] using ramanujanThetaTerm_neg_natCast x y (n + 1))
            | simpa only [Int.negSucc_eq, hxy] using ramanujanThetaTerm_neg_natCast x y (n + 1)
  unfold ramanujanTheta
  rw [hrec, tsum_int_rec hp hn, hp.tsum_eq_zero_add]
  simp [thetaNatTerm]

private theorem J_shift (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) :
    J q (a * q) * a = J q a := by
  have h1 : pinf (-a) q = (1 + a) * pinf (-(a * q)) q := by
    simpa only [sub_neg_eq_add, neg_mul] using product_head (-a) q hq
  have h2 : pinf (-a⁻¹) q = (1 + a⁻¹) * pinf (-(q / a)) q := by
    rw [div_eq_mul_inv, mul_comm q a⁻¹]
    simpa only [sub_neg_eq_add, neg_mul] using product_head (-a⁻¹) q hq
  unfold J
  rw [show q / (a * q) = a⁻¹ by field_simp [ha, hq0],
    h1, h2]
  field_simp [ha] <;> ring

private theorem B_shift (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) :
    B q (a * q) + B q a = J q (a * q) := by
  have hxy : (a * q) * a⁻¹ = q := by field_simp [ha]
  have hd : q / (a * q) = a⁻¹ := by field_simp [ha, hq0]
  have hi : (a * q)⁻¹ * q = a⁻¹ := by field_simp [ha, hq0]
  calc
    B q (a * q) + B q a =
        1 + (bSeries q ((a * q) * q) + bSeries q (a * q)) +
          (bSeries q (a⁻¹ * q) + bSeries q a⁻¹) := by
      unfold B
      rw [hi]
      ring
    _ = ramanujanTheta (a * q) a⁻¹ := by
      rw [bSeries_add q (a * q) hq, bSeries_add q a⁻¹ hq,
        theta_halves (a * q) a⁻¹ q hxy hq]
    _ = J q (a * q) := by
      rw [ramanujanTheta_eq_thetaProduct _ _ (mul_ne_zero ha hq0)
        (inv_ne_zero ha) (by rw [hxy]; exact hq)]
      simp only [ramanujanThetaProduct, hxy, J, hd]

private theorem bSeries_diff (q : ℂ) (hq : ‖q‖ < 1) :
    Differentiable ℂ (bSeries q) := by
  intro c
  obtain ⟨C, hC, hbd⟩ := inv_plus_bound q hq
  let M : ℝ := ‖c‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMn : ‖(M : ℂ)‖ = M := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
  have ht : Summable (fun n : ℕ => ‖thetaNatTerm (M : ℂ) q (n + 1)‖) :=
    ((summable_nat_add_iff 1).2 (summable_thetaNatTerm (M : ℂ) q hq)).norm
  have hs := ht.mul_left C
  have hterms (n : ℕ) : DifferentiableOn ℂ
      (fun z => bTerm q z n) (Metric.ball c 1) := by
    unfold bTerm thetaNatTerm
    fun_prop
  have hmajor (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball c 1) :
      ‖bTerm q z n‖ ≤ C * ‖thetaNatTerm (M : ℂ) q (n + 1)‖ := by
    have hz' : ‖z - c‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzM : ‖z‖ ≤ M := by
      calc
        ‖z‖ = ‖z - c + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    have hθ : ‖thetaNatTerm z q (n + 1)‖ ≤
        ‖thetaNatTerm (M : ℂ) q (n + 1)‖ := by
      simp only [thetaNatTerm, norm_mul, norm_pow, hMn]
      gcongr
    rw [bTerm, div_eq_mul_inv, norm_mul, mul_comm]
    exact mul_le_mul (hbd n) hθ (norm_nonneg _) hC
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    hs hterms Metric.isOpen_ball hmajor
  exact hd.differentiableAt (Metric.ball_mem_nhds c (by norm_num))

private theorem B_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (B q) ({0}ᶜ : Set ℂ) := by
  intro a ha
  have ha0 : a ≠ 0 := ha
  have h1 := (bSeries_diff q hq (a * q)).comp a
    (differentiableAt_id.mul_const q)
  have h2 := (bSeries_diff q hq (a⁻¹ * q)).comp a
    ((hasDerivAt_inv ha0).differentiableAt.mul_const q)
  have h0 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ) / 2) a := by
    fun_prop
  unfold B
  exact ((h0.add h1).add h2).differentiableWithinAt

private def wt (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * poch q (Q q) n * q ^ (n ^ 2)

private def U (q a : ℂ) : ℂ := -(a * Q q)
private def V (q a : ℂ) : ℂ := -(Q q / a)

private def quotientSeries (q a : ℂ) : ℂ :=
  ∑' n : ℕ, wt q n / (poch (U q a) (Q q) n * poch (V q a) (Q q) n)

private def tailTerm (q u v : ℂ) (n : ℕ) : ℂ :=
  wt q n * pinf (u * (Q q) ^ n) (Q q) *
    pinf (v * (Q q) ^ n) (Q q)

private def tailSeries (q u v : ℂ) : ℂ := ∑' n : ℕ, tailTerm q u v n

private def L (q a : ℂ) : ℂ :=
  pinf (-(a * q)) q * pinf (-(q / a)) q * pinf q q *
    quotientSeries q a

-- The analytic extension of L in the parameter a, after clearing all
-- finite-product denominators. It is defined at the pole orbit as well.
private def Lclear (q a : ℂ) : ℂ :=
  pinf (-(a * q)) (Q q) * pinf (-(q / a)) (Q q) * pinf q q *
    tailSeries q (U q a) (V q a)

private theorem tail_eq (q a : ℂ) (hq : ‖q‖ < 1)
    (hu : ∀ n : ℕ, poch (U q a) (Q q) n ≠ 0)
    (hv : ∀ n : ℕ, poch (V q a) (Q q) n ≠ 0) :
    pinf (U q a) (Q q) * pinf (V q a) (Q q) *
      quotientSeries q a = tailSeries q (U q a) (V q a) := by
  unfold quotientSeries tailSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold tailTerm
  have hU : pinf (U q a) (Q q) =
      poch (U q a) (Q q) n * pinf (U q a * (Q q) ^ n) (Q q) :=
    qPochhammerInfinity_eq_finite_mul_shift (U q a) (Q q) (squareDisk q hq) n
  have hV : pinf (V q a) (Q q) =
      poch (V q a) (Q q) n * pinf (V q a * (Q q) ^ n) (Q q) :=
    qPochhammerInfinity_eq_finite_mul_shift (V q a) (Q q) (squareDisk q hq) n
  rw [hU, hV]
  have hcancel (x y u v w : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * u) * (y * v) * (w / (x * y)) = w * u * v := by
    field_simp [hx, hy] <;> ring
  exact hcancel _ _ _ _ _ (hu n) (hv n)

private theorem Lclear_eq (q a : ℂ) (hq : ‖q‖ < 1)
    (hu : ∀ n : ℕ, poch (U q a) (Q q) n ≠ 0)
    (hv : ∀ n : ℕ, poch (V q a) (Q q) n ≠ 0) :
    Lclear q a = L q a := by
  have h1 : pinf (-(a * q)) q =
      pinf (-(a * q)) (Q q) * pinf (-(a * q) * q) (Q q) :=
    qPochhammerInfinity_even_odd (-(a * q)) q hq
  have h2 : pinf (-(q / a)) q =
      pinf (-(q / a)) (Q q) * pinf (-(q / a) * q) (Q q) :=
    qPochhammerInfinity_even_odd (-(q / a)) q hq
  rw [show -(a * q) * q = U q a by unfold U Q; ring] at h1
  rw [show -(q / a) * q = V q a by unfold V Q; ring] at h2
  unfold Lclear L
  rw [← tail_eq q a hq hu hv, h1, h2]
  ring

private theorem tail_diff (q : ℂ) (hq : ‖q‖ < 1) (A E : ℂ → ℂ)
    (S : Set ℂ) (hS : IsOpen S)
    (hA : DifferentiableOn ℂ A S) (hE : DifferentiableOn ℂ E S) :
    DifferentiableOn ℂ (fun w => tailSeries q (A w) (E w)) S := by
  intro x hx
  have hQ := squareDisk q hq
  have hAx := hA.differentiableAt (hS.mem_nhds hx)
  have hEx := hE.differentiableAt (hS.mem_nhds hx)
  let G : ℂ → ℝ := fun w => ‖A w‖ + ‖E w‖
  let M : ℝ := G x + 1
  have hM : 0 ≤ M := by dsimp [M, G]; positivity
  have hMq : ‖q‖ ≤ M := by
    dsimp [M, G]
    linarith [norm_nonneg (A x), norm_nonneg (E x)]
  have hGc : ContinuousAt G x := hAx.continuousAt.norm.add hEx.continuousAt.norm
  have hlt : G x < M := by dsimp [M]; linarith
  have hnear : ∀ᶠ w in 𝓝 x, G w < M :=
    hGc.tendsto.eventually (isOpen_Iio.mem_nhds hlt)
  have hnbhd : S ∩ {w | G w < M} ∈ 𝓝 x :=
    inter_mem (hS.mem_nhds hx) hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnbhd
  obtain ⟨K, hK, hbound⟩ := finite_and_infinite_pochhammer_uniform_bound637
    (Q q) hQ M hM
  have hsum : Summable (fun n : ℕ => K ^ 3 * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
  have hterms (n : ℕ) : DifferentiableOn ℂ
      (fun w => tailTerm q (A w) (E w) n) (Metric.ball x δ) := by
    intro w hw
    have hwS := (hball hw).1
    have h1 := (hA.differentiableAt (hS.mem_nhds hwS)).mul_const ((Q q) ^ n)
    have h2 := (hE.differentiableAt (hS.mem_nhds hwS)).mul_const ((Q q) ^ n)
    have h3 := (poch_differentiable637 (Q q) hQ
      (A w * (Q q) ^ n)).comp w h1
    have h4 := (poch_differentiable637 (Q q) hQ
      (E w * (Q q) ^ n)).comp w h2
    exact ((h3.const_mul (wt q n)).mul h4).differentiableWithinAt
  have hmajor (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball x δ) :
      ‖tailTerm q (A w) (E w) n‖ ≤ K ^ 3 * ‖q‖ ^ n := by
    have hwM : ‖A w‖ + ‖E w‖ < M := (hball hw).2
    have hMA : ‖A w‖ ≤ M := by linarith [norm_nonneg (E w)]
    have hME : ‖E w‖ ≤ M := by linarith [norm_nonneg (A w)]
    have hshift (z : ℂ) (hz : ‖z‖ ≤ M) :
        ‖z * (Q q) ^ n‖ ≤ M := by
      rw [norm_mul, norm_pow]
      calc
        ‖z‖ * ‖Q q‖ ^ n ≤ M * 1 :=
          mul_le_mul hz (pow_le_one₀ (norm_nonneg _) hQ.le)
            (pow_nonneg (norm_nonneg _) _) hM
        _ = M := mul_one M
    have h1 := (hbound q hMq).1 n
    have h2 := (hbound _ (hshift _ hMA)).2
    have h3 := (hbound _ (hshift _ hME)).2
    have h4 : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (square_ge n)
    calc
      ‖tailTerm q (A w) (E w) n‖ =
          ‖poch q (Q q) n‖ * ‖q‖ ^ (n ^ 2) *
            ‖pinf (A w * (Q q) ^ n) (Q q)‖ *
            ‖pinf (E w * (Q q) ^ n) (Q q)‖ := by
        simp [tailTerm, wt, norm_mul, norm_pow]
      _ ≤ K * ‖q‖ ^ n * K * K := by gcongr
      _ = K ^ 3 * ‖q‖ ^ n := by ring
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    hsum hterms Metric.isOpen_ball hmajor
  exact (hd.differentiableAt (Metric.ball_mem_nhds x hδ)).differentiableWithinAt

private theorem Lclear_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (Lclear q) ({0}ᶜ : Set ℂ) := by
  let S : Set ℂ := {0}ᶜ
  have hS : IsOpen S := isOpen_compl_singleton
  have hQ := squareDisk q hq
  have hP (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F S) :
      DifferentiableOn ℂ (fun w => pinf (F w) (Q q)) S := by
    intro w hw
    exact ((poch_differentiable637 (Q q) hQ (F w)).comp w
      (hF.differentiableAt (hS.mem_nhds hw))).differentiableWithinAt
  have ha (z : ℂ) : DifferentiableOn ℂ (fun w : ℂ => -(w * z)) S :=
    (differentiableOn_id.mul_const z).neg
  have hb (z : ℂ) : DifferentiableOn ℂ (fun w : ℂ => -(z / w)) S :=
    ((differentiableOn_const (c := z)).div differentiableOn_id
      (fun _ hw => hw)).neg
  have ht := tail_diff q hq (U q) (V q) S hS
    (ha (Q q)) (hb (Q q))
  have hprod := ((hP _ (ha q)).mul (hP _ (hb q))).mul
    (differentiableOn_const (c := pinf q q))
  exact hprod.mul ht

private def W (q : ℂ) (j : ℤ) : ℂ := q ^ (2 * j ^ 2 + j)
private def fTerm (q a : ℂ) (j : ℤ) : ℂ := W q j / (1 + a * (Q q) ^ j)
private def F (q a : ℂ) : ℂ := ∑' j : ℤ, fTerm q a j
private def C (q : ℂ) : ℂ := pinf q (Q q) / pinf (Q q) (Q q)

private def Regular (q a : ℂ) : Prop :=
  ∀ j : ℤ, a ≠ -((Q q) ^ j)

private theorem base_zpow (q : ℂ) (j : ℤ) : (Q q) ^ j = q ^ (2 * j) := by
  rw [zpow_mul] <;> rfl

private theorem twice_forward (j : ℤ) :
    2 * thetaForwardInteger j = j * (j + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one j)

private theorem twice_backward (j : ℤ) :
    2 * thetaBackwardInteger j = j * (j - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ j * (j - 1) := by
    convert Int.two_dvd_mul_add_one (j - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem W_theta (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    W q j = ramanujanThetaTerm (q ^ 3) q j := by
  have he : 2 * j ^ 2 + j =
      3 * thetaForwardInteger j + thetaBackwardInteger j := by
    nlinarith [twice_forward j, twice_backward j]
  unfold W ramanujanThetaTerm
  rw [he, zpow_add₀ hq0, zpow_mul,
    ← thetaForwardExponent_cast, ← thetaBackwardExponent_cast]
  <;> simp only [zpow_natCast, zpow_ofNat] <;> rfl

private theorem W_summable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (W q) := by
  have h : ‖q ^ 3 * q‖ < 1 := by
    rw [← pow_succ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (thetaSummable_of_norm_mul_lt_one (q ^ 3) q h).congr
    (fun j => (W_theta q hq0 j).symm)

private theorem C_W (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    C q * (∑' j : ℤ, W q j) = 1 := by
  have hQ := squareDisk q hq
  have h4 : ‖q ^ 3 * q‖ < 1 := by
    rw [← pow_succ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta : (∑' j : ℤ, W q j) =
      pinf (-(q ^ 3)) ((Q q) ^ 2) * pinf (-q) ((Q q) ^ 2) *
        pinf ((Q q) ^ 2) ((Q q) ^ 2) := by
    calc
      (∑' j : ℤ, W q j) = ramanujanTheta (q ^ 3) q :=
        tsum_congr (W_theta q hq0)
      _ = _ := by
        rw [ramanujanTheta_eq_thetaProduct _ _ (pow_ne_zero 3 hq0) hq0 h4,
          ramanujanThetaProduct, show q ^ 3 * q = (Q q) ^ 2 by unfold Q; ring]
  have hm : pinf (-q) (Q q) =
      pinf (-q) ((Q q) ^ 2) * pinf ((-q) * Q q) ((Q q) ^ 2) :=
    qPochhammerInfinity_even_odd (-q) (Q q) hQ
  rw [show (-q) * Q q = -(q ^ 3) by unfold Q; ring] at hm
  have he : pinf (Q q) (Q q) =
      pinf (Q q) ((Q q) ^ 2) * pinf (Q q * Q q) ((Q q) ^ 2) :=
    qPochhammerInfinity_even_odd (Q q) (Q q) hQ
  rw [show Q q * Q q = (Q q) ^ 2 by ring] at he
  have hneg : pinf q (Q q) * pinf (-q) (Q q) =
      pinf (Q q) ((Q q) ^ 2) :=
    qPochhammerInfinity_mul_neg q (Q q) hQ
  have hprod : pinf q (Q q) * (∑' j : ℤ, W q j) = pinf (Q q) (Q q) := by
    rw [htheta]
    calc
      _ = pinf q (Q q) * pinf (-q) (Q q) *
          pinf ((Q q) ^ 2) ((Q q) ^ 2) := by rw [hm]; ring
      _ = _ := by rw [hneg, ← he]
  have hne := eulerPochhammerInfinity_ne_zero (Q q) hQ
  unfold C
  rw [div_mul_eq_mul_div₀, hprod, div_self hne]

private theorem f_pos (q a : ℂ) (n : ℕ) :
    fTerm q a (n : ℤ) =
      q ^ (2 * n ^ 2 + n) * (1 + a * (Q q) ^ n)⁻¹ := by
  unfold fTerm W
  rw [show 2 * (n : ℤ) ^ 2 + n = ((2 * n ^ 2 + n : ℕ) : ℤ) by norm_num,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]

private theorem f_neg (q a : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    fTerm q a (-(n : ℤ)) =
      q ^ (2 * n ^ 2 + n) * ((Q q) ^ n + a)⁻¹ := by
  have hx : (Q q) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
  unfold fTerm W
  rw [zpow_neg, zpow_natCast,
    show 1 + a * ((Q q) ^ n)⁻¹ = ((Q q) ^ n + a) / (Q q) ^ n by
      field_simp [hx] <;> ring,
    div_div_eq_mul_div]
  have hnum : q ^ (2 * (-(n : ℤ)) ^ 2 + -(n : ℤ)) * (Q q) ^ n =
      q ^ (2 * n ^ 2 + n) := by
    rw [← zpow_natCast (Q q) n, base_zpow, ← zpow_add₀ hq0,
      ← zpow_natCast q (2 * n ^ 2 + n)]
    congr 1
    push_cast
    ring
  rw [hnum, div_eq_mul_inv]

private theorem F_summable (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) : Summable (fTerm q a) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (squareDisk q hq)
  have hd1 : Tendsto (fun n : ℕ => 1 + a * (Q q) ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hp.const_mul a)
  have hd2 : Tendsto (fun n : ℕ => (Q q) ^ n + a) atTop (𝓝 a) := by
    simpa using hp.add tendsto_const_nhds
  have hk : ∀ n : ℕ, n ≤ 2 * n ^ 2 + n := by
    intro n
    omega
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (PF.summable_pow_mul_of_tendsto hq
      (k := fun n => 2 * n ^ 2 + n) hk
      (hd1.inv₀ one_ne_zero)).congr (fun n => (f_pos q a n).symm)
  · exact (PF.summable_pow_mul_of_tendsto hq
      (k := fun n => 2 * n ^ 2 + n) hk
      (hd2.inv₀ ha)).congr (fun n => (f_neg q a hq0 n).symm)

private theorem regular_den (q a : ℂ) (hq0 : q ≠ 0)
    (hr : Regular q a) (j : ℤ) : 1 + a * (Q q) ^ j ≠ 0 := by
  intro hz
  apply hr (-j)
  rw [zpow_neg]
  have hx := zpow_ne_zero j (pow_ne_zero 2 hq0)
  apply mul_right_cancel₀ hx
  rw [neg_mul, inv_mul_cancel₀ hx]
  linear_combination hz

private theorem F_pointwise (q a : ℂ) (hq0 : q ≠ 0)
    (hr : Regular q a) (j : ℤ) :
    fTerm q (a * Q q) (j - 1) =
      a ^ 2 * q * fTerm q a j + W q (j - 1) - a * q * W q (-j) := by
  have hQ0 : Q q ≠ 0 := pow_ne_zero _ hq0
  have hx : (Q q) ^ j ≠ 0 := zpow_ne_zero _ hQ0
  have hd := regular_den q a hq0 hr j
  have hxprev : (Q q) ^ (j - 1) = (Q q) ^ j / Q q := by
    rw [zpow_sub₀ hQ0, zpow_one]
  have hden : 1 + (a * Q q) * (Q q) ^ (j - 1) =
      1 + a * (Q q) ^ j := by
    rw [hxprev]
    field_simp [hQ0] <;> ring
  have h1 : W q (j - 1) * ((Q q) ^ j) ^ 2 = q * W q j := by
    unfold W
    rw [base_zpow, ← zpow_natCast (q ^ (2 * j)) 2, ← zpow_mul,
      ← zpow_add₀ hq0]
    have he : 2 * (j - 1) ^ 2 + (j - 1) + 2 * j * ((2 : ℕ) : ℤ) =
        1 + (2 * j ^ 2 + j) := by
      norm_num <;> ring
    rw [he, zpow_add₀ hq0, zpow_one]
  have h2 : W q (-j) * (Q q) ^ j = W q j := by
    unfold W
    rw [base_zpow, ← zpow_add₀ hq0]
    congr 1
    ring
  have h1' := (eq_div_iff (pow_ne_zero 2 hx)).2 h1
  have h2' := (eq_div_iff hx).2 h2
  unfold fTerm
  rw [hden, h1', h2']
  have halg (x d w : ℂ) (hx' : x ≠ 0) (hd' : d ≠ 0)
      (hde : d = 1 + a * x) :
      (q * w / x ^ 2) / d =
        a ^ 2 * q * (w / d) + q * w / x ^ 2 - a * q * (w / x) := by
    field_simp [hx', hd'] <;> simp only [hde] <;> ring
  exact halg _ _ _ hx hd rfl

private theorem F_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hr : Regular q a) :
    F q (a * Q q) = a ^ 2 * q * F q a +
      (1 - a * q) * (∑' j : ℤ, W q j) := by
  let es : ℤ ≃ ℤ := Equiv.addRight (-1)
  let en : ℤ ≃ ℤ := ⟨fun j => -j, fun j => -j,
    fun j => neg_neg j, fun j => neg_neg j⟩
  have he1 : (∑' j : ℤ, W q (j - 1)) = ∑' j : ℤ, W q j := by
    change (∑' j : ℤ, W q (es j)) = _
    exact es.tsum_eq _
  have he2 : (∑' j : ℤ, W q (-j)) = ∑' j : ℤ, W q j := en.tsum_eq _
  have hs := F_summable q a hq hq0 ha
  have hw := W_summable q hq hq0
  have hw1 : Summable (fun j : ℤ => W q (j - 1)) := by
    change Summable (fun j : ℤ => W q (es j))
    exact hw.comp_injective es.injective
  have hw2 : Summable (fun j : ℤ => W q (-j)) := hw.comp_injective en.injective
  have hf : (∑' j : ℤ, fTerm q (a * Q q) (j - 1)) = F q (a * Q q) := by
    change (∑' j : ℤ, fTerm q (a * Q q) (es j)) = _
    exact es.tsum_eq _
  rw [← hf]
  calc
    (∑' j : ℤ, fTerm q (a * Q q) (j - 1)) =
      ∑' j : ℤ, (a ^ 2 * q * fTerm q a j + W q (j - 1) - a * q * W q (-j)) :=
        tsum_congr (F_pointwise q a hq0 hr)
    _ = _ := by
      rw [((hs.mul_left (a ^ 2 * q)).add hw1).tsum_sub (hw2.mul_left (a * q)),
        (hs.mul_left (a ^ 2 * q)).tsum_add hw1,
        tsum_mul_left, tsum_mul_left, he1, he2]
      unfold F
      ring

private theorem regular_mul (q a : ℂ) (hq0 : q ≠ 0) (hr : Regular q a) :
    Regular q (a * Q q) := by
  intro j h
  apply hr (j - 1)
  apply mul_right_cancel₀ (pow_ne_zero 2 hq0)
  rw [zpow_sub₀ (pow_ne_zero 2 hq0), zpow_one]
  field_simp [hq0]
  simpa [Q, mul_assoc] using h

private theorem regular_prefixes (q a : ℂ) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hr : Regular q a) :
    (∀ n : ℕ, poch (U q a) (Q q) n ≠ 0) ∧
      (∀ n : ℕ, poch (V q a) (Q q) n ≠ 0) := by
  constructor
  · unfold U
    apply PF.poch_ne_zero_of
    intro n
    have h := regular_den q a hq0 hr ((n + 1 : ℕ) : ℤ)
    rw [zpow_natCast, pow_succ'] at h
    simpa only [mul_assoc] using h
  · unfold V
    apply PF.poch_ne_zero_of
    intro n hz
    apply hr ((n + 1 : ℕ) : ℤ)
    rw [zpow_natCast, pow_succ']
    have he : 1 + (Q q * (Q q) ^ n) / a = 0 := by
      convert hz using 1 <;> (try rfl) <;> ring
    field_simp [ha] at he
    linear_combination he

private theorem Lclear_generic (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (hr : Regular q a) :
    Lclear q a = C q * J q a * F q a := by
  obtain ⟨hu, hv⟩ := regular_prefixes q a hq0 ha hr
  have hhead : 1 + a ≠ 0 := by
    simpa using regular_den q a hq0 hr 0
  have hdom : Entry_12_2_1.Domain q a := ⟨hq, hq0, ha, fun j => by
    simpa only [base_zpow] using hr j⟩
  have hpf := Entry_12_2_1.entry_12_2_1 q a hdom
  have hF : (∑' j : ℤ, q ^ (2 * j ^ 2 + j) / (1 + a * q ^ (2 * j))) =
      F q a := by
    unfold F
    apply tsum_congr
    intro j
    simp only [fTerm, W, base_zpow]
  rw [hF] at hpf
  change C q * F q a =
    ∑' n : ℕ, wt q n /
      (poch (-a) (Q q) (n + 1) * poch (V q a) (Q q) n) at hpf
  have hS : quotientSeries q a = (1 + a) * (C q * F q a) := by
    rw [hpf, ← tsum_mul_left]
    unfold quotientSeries
    apply tsum_congr
    intro n
    have hprefix : poch (-a) (Q q) (n + 1) =
        (1 + a) * poch (U q a) (Q q) n := by
      simpa only [poch, U, neg_mul, sub_neg_eq_add] using
        (finiteQPoch_succ_head (-a) (Q q) n)
    rw [hprefix]
    have hcancel (x y d w : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
        (hd : d ≠ 0) :
        w / (x * y) = d * (w / ((d * x) * y)) := by
      field_simp [hx, hy, hd] <;> ring
    exact hcancel _ _ _ _ (hu n) (hv n) hhead
  have hJ : J q a = (1 + a) *
      (pinf (-(a * q)) q * pinf (-(q / a)) q * pinf q q) := by
    unfold J
    rw [product_head (-a) q hq, sub_neg_eq_add, neg_mul]
    ring
  rw [Lclear_eq q a hq hu hv, L, hS, hJ]
  ring

private def defect (q a : ℂ) : ℂ := Lclear q a - B q a - B q (-1)

private theorem defect_diff (q : ℂ) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (defect q) ({0}ᶜ : Set ℂ) :=
  ((Lclear_diff q hq).sub (B_diff q hq)).sub (differentiableOn_const _)

private theorem defect_shift_regular (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (hr : Regular q a) :
    defect q (a * Q q) = defect q a := by
  have haQ : a * Q q ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hq0)
  have hL := Lclear_generic q a hq hq0 ha hr
  have hL' := Lclear_generic q (a * Q q) hq hq0 haQ (regular_mul q a hq0 hr)
  have hF := F_shift q a hq hq0 ha hr
  have hj := J_shift q a hq hq0 ha
  have hj' := J_shift q (a * q) hq hq0 (mul_ne_zero ha hq0)
  have hb := B_shift q a hq hq0 ha
  have hb' := B_shift q (a * q) hq hq0 (mul_ne_zero ha hq0)
  rw [show (a * q) * q = a * Q q by unfold Q; ring] at hj' hb'
  have hjscale : a ^ 2 * q * J q (a * Q q) = J q a := by
    calc
      _ = (J q (a * Q q) * (a * q)) * a := by ring
      _ = J q a := by rw [hj', hj]
  have hJlink : a * q * J q (a * Q q) = J q (a * q) := by
    rw [mul_comm, hj']
  have hLd : Lclear q (a * Q q) - Lclear q a =
      J q (a * Q q) - J q (a * q) := by
    rw [hL', hL, hF]
    calc
      _ = C q * (a ^ 2 * q * J q (a * Q q)) * F q a -
          C q * J q a * F q a +
          (C q * (∑' j : ℤ, W q j)) *
            (J q (a * Q q) - a * q * J q (a * Q q)) := by ring
      _ = _ := by rw [hjscale, hJlink, C_W q hq hq0]; ring
  unfold defect
  linear_combination hLd - hb' + hb

private theorem regular_annulus (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hl : ‖Q q‖ < ‖a‖) (hu : ‖a‖ < 1) : Regular q a := by
  have hQ := squareDisk q hq
  have hρ : 0 < ‖Q q‖ := norm_pos_iff.mpr (pow_ne_zero 2 hq0)
  intro j hj
  have he : ‖a‖ = ‖Q q‖ ^ j := by rw [hj, norm_neg, norm_zpow]
  cases j with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at he
    cases n with
    | zero => simp at he; linarith
    | succ n =>
      have hle : ‖Q q‖ ^ (n + 1) ≤ ‖Q q‖ := by
        simpa using (pow_le_pow_of_le_one (norm_nonneg (Q q)) hQ.le
          (show 1 ≤ n + 1 by omega))
      linarith
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast] at he
    have hp : 0 < ‖Q q‖ ^ (n + 1) := pow_pos hρ _
    have hle : ‖Q q‖ ^ (n + 1) ≤ 1 :=
      pow_le_one₀ hρ.le hQ.le
    have hi : 1 ≤ (‖Q q‖ ^ (n + 1))⁻¹ :=
      one_le_inv_iff₀.mpr ⟨hp, hle⟩
    linarith

private theorem defect_periodic (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ a : ℂ, a ≠ 0 → defect q (Q q * a) = defect q a := by
  let S : Set ℂ := {0}ᶜ
  have hS : IsOpen S := isOpen_compl_singleton
  have hconn : IsPreconnected S :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  let g : ℂ → ℂ := fun a => defect q (Q q * a) - defect q a
  have hd : DifferentiableOn ℂ g S := by
    intro a ha
    have h1 := (defect_diff q hq).differentiableAt (hS.mem_nhds ha)
    have hqa : Q q * a ∈ S := mul_ne_zero (pow_ne_zero 2 hq0) ha
    have h2 := (defect_diff q hq).differentiableAt (hS.mem_nhds hqa)
    exact ((h2.comp a (differentiableAt_id.const_mul (Q q))).sub h1).differentiableWithinAt
  have hf := hd.analyticOnNhd hS
  let t : ℝ := (‖Q q‖ + 1) / 2
  have hQ := squareDisk q hq
  have ht : 0 < t := by dsimp [t]; linarith [norm_nonneg (Q q)]
  have hn : ‖(t : ℂ)‖ = t := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hlt : ‖Q q‖ < ‖(t : ℂ)‖ := by rw [hn]; dsimp [t]; linarith
  have htu : ‖(t : ℂ)‖ < 1 := by rw [hn]; dsimp [t]; linarith
  have htS : (t : ℂ) ∈ S := norm_pos_iff.mp ((norm_nonneg (Q q)).trans_lt hlt)
  have hopen : IsOpen {z : ℂ | ‖Q q‖ < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hz : ∀ᶠ z in 𝓝 (t : ℂ), g z = 0 := by
    filter_upwards [hopen.mem_nhds ⟨hlt, htu⟩] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg (Q q)).trans_lt hz.1)
    have hh := defect_shift_regular q z hq hq0 hz0
      (regular_annulus q z hq hq0 hz.1 hz.2)
    dsimp [g]
    rw [mul_comm (Q q) z, hh, sub_self]
  have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn htS hz
  intro a ha
  exact sub_eq_zero.mp (hall ha)

private theorem defect_zero (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) : defect q a = 0 := by
  obtain ⟨c, hc⟩ :=
    RNotes.PartIII.Chapter02.Entry_2_1_2.GDup.qperiodic_holomorphic_const212
      (Q q) (squareDisk q hq) (pow_ne_zero 2 hq0) (defect q)
      (fun z hz => (defect_diff q hq).differentiableAt
        (isOpen_compl_singleton.mem_nhds (show z ∈ ({0}ᶜ : Set ℂ) from hz)))
      (defect_periodic q hq hq0)
  have hparam : -(q / (-q)) = (1 : ℂ) := by field_simp [hq0]
  have hL : Lclear q (-q) = 0 := by
    unfold Lclear
    rw [hparam, product_one_zero (Q q) (squareDisk q hq)]
    ring
  have hJ : J q (-q) = 0 := by
    unfold J
    rw [hparam, product_one_zero q hq]
    ring
  have hb := B_shift q (-1) hq hq0 (by norm_num)
  rw [neg_one_mul, hJ] at hb
  have hd : defect q (-q) = 0 := by
    unfold defect
    rw [hL]
    linear_combination -hb
  have hcn := hc (-q) (neg_ne_zero.mpr hq0)
  rw [hd] at hcn
  rw [hc a ha, ← hcn]

private theorem B_rhs (q a : ℂ) (hq : ‖q‖ < 1) :
    B q a + B q (-1) =
      1 + ∑' n : ℕ,
        (2 * (-1 : ℂ) ^ (n + 1) + a ^ (n + 1) + a ^ (-(n + 1 : ℤ))) *
          q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1)) := by
  have h1 := b_summable q (a * q) hq
  have h2 := b_summable q (a⁻¹ * q) hq
  have h3 := b_summable q ((-1 : ℂ) * q) hq
  have he : (∑' n : ℕ, ((bTerm q (a * q) n + bTerm q (a⁻¹ * q) n) +
      (bTerm q ((-1 : ℂ) * q) n + bTerm q ((-1 : ℂ) * q) n))) =
      ∑' n : ℕ,
        (2 * (-1 : ℂ) ^ (n + 1) + a ^ (n + 1) + a ^ (-(n + 1 : ℤ))) *
          q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1)) := by
    apply tsum_congr
    intro n
    simp only [bTerm_formula]
    have hinv : a ^ (-(n + 1 : ℤ)) = (a⁻¹) ^ (n + 1 : ℕ) := by
      rw [zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by norm_num,
        zpow_natCast, ← inv_pow]
    rw [hinv]
    ring
  rw [(h1.add h2).tsum_add (h3.add h3), h1.tsum_add h2, h3.tsum_add h3] at he
  unfold B bSeries
  simp only [inv_neg, inv_one] at *
  rw [← he]
  ring

private theorem zero_base (a : ℂ) :
    RNotes.PartI.Chapter12.entry_12_4_2 0 a := by
  unfold RNotes.PartI.Chapter12.entry_12_4_2
  intro h
  have hp : pinf (0 : ℂ) 0 = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  have hS :
      (∑' n : ℕ, (-1 : ℂ) ^ n * poch 0 0 n * (0 : ℂ) ^ (n ^ 2) /
        (poch 0 0 n * poch 0 0 n)) = 1 := by
    rw [tsum_eq_sum (s := {0})]
    · simp [Upstream.finiteQPoch_zero]
    · intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow (pow_ne_zero 2 hn0)]
  have hR :
      (∑' n : ℕ,
        (2 * (-1 : ℂ) ^ (n + 1) + a ^ (n + 1) + a ^ (-(n + 1 : ℤ))) *
          (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) /
          (1 + (0 : ℂ) ^ (n + 1))) = 0 := by
    calc
      _ = ∑' _n : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        have hn : (n + 1) * (n + 2) / 2 ≠ 0 := by
          have h : 2 ≤ (n + 1) * (n + 2) := by
            exact Nat.mul_le_mul (show 1 ≤ n + 1 by omega)
              (show 2 ≤ n + 2 by omega)
          omega
        simp [zero_pow hn]
      _ = 0 := by simp
  simp only [mul_zero, zero_div, neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  change pinf 0 0 * pinf 0 0 * pinf 0 0 *
      (∑' n : ℕ, (-1 : ℂ) ^ n * poch 0 0 n * (0 : ℂ) ^ (n ^ 2) /
        (poch 0 0 n * poch 0 0 n)) =
    1 + (∑' n : ℕ,
      (2 * (-1 : ℂ) ^ (n + 1) + a ^ (n + 1) + a ^ (-(n + 1 : ℤ))) *
        (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) / (1 + (0 : ℂ) ^ (n + 1)))
  rw [hp, hS, hR] <;> ring

/-- Entry 12.4.2: `entry_12_4_2` holds for all parameters. -/
theorem entry_12_4_2 (q a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_2 q a := by
  by_cases hq0 : q = 0
  · subst q
    exact zero_base a
  unfold RNotes.PartI.Chapter12.entry_12_4_2
  rintro ⟨hq, ha, hden⟩
  change ‖q‖ < 1 at hq
  have hu : ∀ n : ℕ, poch (U q a) (Q q) n ≠ 0 := by
    unfold U
    apply PF.poch_ne_zero_of
    intro k
    have hh := (hden k).1
    change 1 + a * q ^ (2 * k + 2) ≠ 0 at hh
    simpa only [Q, pow_add, pow_mul, mul_assoc, mul_comm (q ^ 2)] using hh
  have hv : ∀ n : ℕ, poch (V q a) (Q q) n ≠ 0 := by
    unfold V
    apply PF.poch_ne_zero_of
    intro k
    have hh := (hden k).2
    change 1 + q ^ (2 * k + 2) / a ≠ 0 at hh
    convert hh using 1 <;> (try rfl) <;> simp only [Q, pow_add, pow_mul] <;> ring
  have hz := defect_zero q a hq hq0 ha
  unfold defect at hz
  rw [Lclear_eq q a hq hu hv] at hz
  have he : L q a = B q a + B q (-1) := by linear_combination hz
  rw [B_rhs q a hq] at he
  exact he

end

end RNotes.PartI.Chapter12.Entry_12_4_2


