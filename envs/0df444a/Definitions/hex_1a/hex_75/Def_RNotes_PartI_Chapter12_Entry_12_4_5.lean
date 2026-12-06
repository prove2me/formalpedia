-- Prove2me | Definitions.hex_1a.hex_75.Def_RNotes_PartI_Chapter12_Entry_12_4_5
-- name    : RNotes_PartI_Chapter12_Entry_12_4_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:49:07.970214+00:00
-- url     : https://prove2.me/theorems/1a758492-cef0-5a48-bc1b-acd9f9ee56bc
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_4_5
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_4_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 65 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_4_5 of the rnote repository at 10f18208.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Definitions.hex_35.hex_1f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.4.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.4.5.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_4_5` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_4_5

open RNotes RNotes.PartI.Chapter12
open Filter
open scoped Topology BigOperators
open RNotes.PartII.Chapter06.ClearedSeed637

noncomputable section

local notation "fp" => Upstream.finiteQPoch
local notation "ip" => qPochhammerInfinity
private abbrev Q (q : ℂ) : ℂ := q^2
private def X (q a : ℂ) : ℂ := a*q
private def Y (q a : ℂ) : ℂ := q/a
private def P (q a : ℂ) : ℂ := ip (X q a) (Q q)*ip (Y q a) (Q q)
private def tail (b x : ℂ) (n : ℕ) : ℂ := ip (x*b^n) b

private lemma disk (q : ℂ) (hq : ‖q‖ < 1) : ‖Q q‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private lemma fp_zero_param (b : ℂ) (n : ℕ) : fp 0 b n = 1 := by
  induction n with
  | zero => exact Upstream.finiteQPoch_zero _ _
  | succ n ih => rw [Upstream.finiteQPoch_succ,ih]; simp

private lemma ip_zero_param (b : ℂ) : ip 0 b = 1 := by
  simp [qPochhammerInfinity,qPochhammerFactor]

private lemma fp_mul_neg (x b : ℂ) (n : ℕ) :
    fp x b n * fp (-x) b n = fp (x^2) (b^2) n := by
  induction n with
  | zero => simp only [Upstream.finiteQPoch_zero,mul_one]
  | succ n ih =>
    rw [Upstream.finiteQPoch_succ x b n,Upstream.finiteQPoch_succ (-x) b n,
      Upstream.finiteQPoch_succ (x^2) (b^2) n]
    calc
      _ = (fp x b n * fp (-x) b n)*(1-x^2*(b^2)^n) := by
        rw [← pow_mul b 2 n, show 2*n=n*2 by omega,pow_mul b n 2]
        ring
      _ = _ := by rw [ih]

private lemma ip_cancel (q : ℂ) (hq : ‖q‖ < 1) :
    ip (-q) q * ip q (Q q) = 1 := by
  have h := qPochhammerInfinity_mul_neg q q hq
  have he : ip q q = ip q (Q q) * ip (Q q) (Q q) := by
    have hh := qPochhammerInfinity_even_odd q q hq
    rw [← pow_two q] at hh
    exact hh
  rw [he] at h
  apply mul_right_cancel₀ (eulerPochhammerInfinity_ne_zero (Q q) (disk q hq))
  calc
    _ = ip q (Q q)*ip (Q q) (Q q)*ip (-q) q := by ring
    _ = _ := by rw [h,one_mul]

private lemma head (b x : ℂ) (hb : ‖b‖ < 1) :
    ip x b = (1-x)*ip (x*b) b := by
  simpa [Upstream.finiteQPoch_succ,Upstream.finiteQPoch_zero] using
    qPochhammerInfinity_eq_finite_mul_shift x b hb 1

private lemma tail_step (b x : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    tail b x n = (1-x*b^n)*tail b x (n+1) := by
  unfold tail
  rw [head b (x*b^n) hb,pow_succ,mul_assoc]

private lemma prefix_ne (b x : ℂ) (hb : ‖b‖ < 1) (hx : ip x b ≠ 0) (n : ℕ) :
    fp x b n ≠ 0 := by
  intro hz
  apply hx
  rw [qPochhammerInfinity_eq_finite_mul_shift x b hb n,hz,zero_mul]

private lemma tail_eq_div (b x : ℂ) (hb : ‖b‖ < 1) (hx : ip x b ≠ 0) (n : ℕ) :
    tail b x n = ip x b / fp x b n := by
  apply (eq_div_iff (prefix_ne b x hb hx n)).mpr
  rw [mul_comm]
  exact (qPochhammerInfinity_eq_finite_mul_shift x b hb n).symm

private lemma X_shift (q a : ℂ) : X q (a*Q q) = X q a*Q q := by
  unfold X; ring

private lemma Y_shift (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    Y q (a*Q q) = Y q a/(Q q) := by
  unfold Y Q
  field_simp [ha,hq0] <;> ring

private lemma tail_X_shift (q a : ℂ) (n : ℕ) :
    tail (Q q) (X q (a*Q q)) n = tail (Q q) (X q a) (n+1) := by
  rw [X_shift]
  unfold tail
  congr 1
  rw [pow_succ']
  ring

private lemma tail_Y_shift (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    tail (Q q) (Y q (a*Q q)) (n+1) = tail (Q q) (Y q a) n := by
  rw [Y_shift q a hq0 ha]
  unfold tail
  congr 1
  rw [pow_succ']
  field_simp [pow_ne_zero 2 hq0] <;> ring

private def N (q : ℂ) (n : ℕ) : ℂ := fp (-q) q (2*n)*q^n
private def Lterm (q a : ℂ) (n : ℕ) : ℂ :=
  N q n * tail (Q q) (X q a) (n+1) * tail (Q q) (Y q a) (n+1)
private def Bterm (q a : ℂ) (n : ℕ) : ℂ :=
  N q n * tail (Q q) (X q a) (n+1) * tail (Q q) (Y q a) n
private def Wterm (q a : ℂ) (n : ℕ) : ℂ :=
  fp q (Q q) n * (Q q)^n * fp (X q a) (Q q) n * ip (Y q a) (Q q)
private def Vterm (q a : ℂ) (n : ℕ) : ℂ :=
  ((Q q)^(n*(n+1))/fp q (Q q) (n+1)) * (a⁻¹)^(n+1) *
    tail (Q q) (Y q a) (n+1)
private def Uterm (q a : ℂ) (n : ℕ) : ℂ :=
  ((Q q)^(n^2)/fp q (Q q) n) * (a⁻¹)^(n+1) *
    tail (Q q) (Y q a) n
private def Zterm (q a : ℂ) (n : ℕ) : ℂ :=
  a⁻¹ * ip (Y q a) (Q q) * fp (X q a) (Q q) n * fp q (Q q) n

private def LC (q a : ℂ) : ℂ := (1+1/a)*(∑' n : ℕ,Lterm q a n)
private def RC (q a : ℂ) : ℂ :=
  ip (-q) q*((∑' n : ℕ,Vterm q a n)+(∑' n : ℕ,Wterm q a n))

/-! A common normal-convergence lemma for the three cleared series. -/

private lemma fp_diff (b : ℂ) (n : ℕ) : Differentiable ℂ (fun z => fp z b n) := by
  induction n with
  | zero =>
    simpa only [Upstream.finiteQPoch_zero] using
      (differentiable_const (1:ℂ) : Differentiable ℂ (fun _ : ℂ => (1:ℂ)))
  | succ n ih =>
    have he : (fun z : ℂ => fp z b (n+1)) =
        fun z => fp z b n*(1-z*b^n) := by
      funext z
      exact Upstream.finiteQPoch_succ z b n
    rw [he]
    exact ih.mul (by fun_prop)

private def fac (b x : ℂ) (n : ℕ) (t : Bool) : ℂ :=
  if t then tail b x n else fp x b n

private lemma fac_diff (b : ℂ) (hb : ‖b‖ < 1) (n : ℕ) (t : Bool) :
    Differentiable ℂ (fun x => fac b x n t) := by
  cases t
  · exact fp_diff b n
  · intro z
    change DifferentiableAt ℂ (fun x => tail b x n) z
    exact (poch_differentiable637 b hb (z*b^n)).comp z
      (differentiableAt_id.mul_const (b^n))

private lemma fac_bound (b : ℂ) (hb : ‖b‖ < 1) (M K : ℝ)
    (hM : 0 ≤ M) (hbd : ∀ x : ℂ, ‖x‖ ≤ M →
      (∀ n : ℕ, ‖fp x b n‖ ≤ K) ∧ ‖ip x b‖ ≤ K)
    (x : ℂ) (hx : ‖x‖ ≤ M) (n : ℕ) (t : Bool) :
    ‖fac b x n t‖ ≤ K := by
  cases t
  · exact (hbd x hx).1 n
  · change ‖ip (x*b^n) b‖ ≤ K
    apply (hbd _ ?_).2
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg x)
      (pow_le_one₀ (norm_nonneg b) hb.le)).trans hx

private def fam (b : ℂ) (w : ℕ → ℂ) (x y s : ℂ → ℂ)
    (i j : ℕ → ℕ) (t u : Bool) (a : ℂ) (n : ℕ) : ℂ :=
  w n*(s a)^(n+1)*fac b (x a) (i n) t*fac b (y a) (j n) u

set_option maxHeartbeats 1000000 in
private lemma fam_analytic (b : ℂ) (hb : ‖b‖ < 1)
    (w : ℕ → ℂ) (x y s : ℂ → ℂ) (i j : ℕ → ℕ) (t u : Bool)
    (a : ℂ) (ha : a ≠ 0)
    (dx : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ x z)
    (dy : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ y z)
    (ds : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ s z)
    (M : ℝ) (hM : 0 ≤ M) (hMnear : ∀ᶠ z in 𝓝 a, ‖s z‖ ≤ M)
    (hs : Summable (fun n : ℕ => ‖w n‖*M^(n+1))) :
    Summable (fam b w x y s i j t u a) ∧
      DifferentiableAt ℂ (fun z => ∑' n : ℕ,fam b w x y s i j t u z n) a := by
  let F : ℂ → ℝ := fun z => ‖x z‖+‖y z‖
  let K0 : ℝ := F a+1
  have hK0 : 0 ≤ K0 := by dsimp [K0,F]; positivity
  have hF : ContinuousAt F a := (dx a ha).continuousAt.norm.add (dy a ha).continuousAt.norm
  have hlt : F a < K0 := by dsimp [K0]; linarith
  have hnear : ∀ᶠ z in 𝓝 a, F z < K0 :=
    hF.tendsto.eventually (isOpen_Iio.mem_nhds hlt)
  have hne : ∀ᶠ z : ℂ in 𝓝 a, z ≠ 0 :=
    isOpen_compl_singleton.mem_nhds (show a ∈ ({0}ᶜ : Set ℂ) from ha)
  have hn : {z : ℂ | z ≠ 0 ∧ F z < K0 ∧ ‖s z‖ ≤ M} ∈ 𝓝 a := by
    filter_upwards [hne,hnear,hMnear] with z hz hz' hz''
    exact ⟨hz,hz',hz''⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨K,hK,hbd⟩ := finite_and_infinite_pochhammer_uniform_bound637 b hb K0 hK0
  have hmajor : Summable (fun n : ℕ => (‖w n‖*M^(n+1))*(K*K)) :=
    hs.mul_right _
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball a δ) :
      ‖fam b w x y s i j t u z n‖ ≤ (‖w n‖*M^(n+1))*(K*K) := by
    have h := hball hz
    have hx : ‖x z‖ ≤ K0 := by
      have hh : ‖x z‖+‖y z‖ < K0 := h.2.1
      linarith [norm_nonneg (y z)]
    have hy : ‖y z‖ ≤ K0 := by
      have hh : ‖x z‖+‖y z‖ < K0 := h.2.1
      linarith [norm_nonneg (x z)]
    have hs' : ‖s z‖^(n+1) ≤ M^(n+1) := pow_le_pow_left₀ (norm_nonneg _) h.2.2 _
    have hx' := fac_bound b hb K0 K hK0 hbd (x z) hx (i n) t
    have hy' := fac_bound b hb K0 K hK0 hbd (y z) hy (j n) u
    simp only [fam,norm_mul,norm_pow]
    calc
      _ ≤ (‖w n‖*M^(n+1))*K*K := by gcongr
      _ = _ := by ring
  have hterms (n : ℕ) : DifferentiableOn ℂ
      (fun z => fam b w x y s i j t u z n) (Metric.ball a δ) := by
    intro z hz
    have hz0 : z ≠ 0 := (hball hz).1
    have hx := ((fac_diff b hb (i n) t) (x z)).comp z (dx z hz0)
    have hy := ((fac_diff b hb (j n) u) (y z)).comp z (dy z hz0)
    exact (((((ds z hz0).pow (n+1)).const_mul (w n)).mul hx).mul hy).differentiableWithinAt
  refine ⟨hmajor.of_norm_bounded (fun n => hbound n a (Metric.mem_ball_self hδ)),?_⟩
  exact (Complex.differentiableOn_tsum_of_summable_norm
    hmajor hterms Metric.isOpen_ball hbound).differentiableAt (Metric.ball_mem_nhds a hδ)

private lemma X_diff (q a : ℂ) : DifferentiableAt ℂ (X q) a := by unfold X; fun_prop
private lemma Y_diff (q a : ℂ) (ha : a ≠ 0) : DifferentiableAt ℂ (Y q) a :=
  (differentiableAt_const q).div differentiableAt_id ha

private lemma N_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (N q) := by
  obtain ⟨K,hK⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K).of_norm_bounded
  intro n
  simp only [N,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hK (2*n)) (pow_nonneg (norm_nonneg q) n)

private lemma L_family (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (j : ℕ → ℕ) :
    Summable (fun n : ℕ => N q n*tail (Q q) (X q a) (n+1)*tail (Q q) (Y q a) (j n)) ∧
    DifferentiableAt ℂ (fun z => ∑' n : ℕ,N q n*tail (Q q) (X q z) (n+1)*tail (Q q) (Y q z) (j n)) a := by
  have hs : Summable (fun n : ℕ => ‖N q n‖*(1:ℝ)^(n+1)) := by
    simpa only [one_pow,mul_one] using (N_summable q hq).norm
  have h := fam_analytic (Q q) (disk q hq) (N q) (X q) (Y q) (fun _ => 1)
    (fun n => n+1) j true true a ha (fun z _ => X_diff q z) (Y_diff q)
    (fun _ _ => differentiableAt_const (1:ℂ)) 1 zero_le_one (by simp) hs
  have he : fam (Q q) (N q) (X q) (Y q) (fun _ => 1)
      (fun n => n+1) j true true a =
      (fun n : ℕ => N q n*tail (Q q) (X q a) (n+1)*tail (Q q) (Y q a) (j n)) := by
    funext n
    simp only [fam,fac,if_true,one_pow,mul_one]
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact h.1
  · simpa only [fam,fac,if_true,one_pow,mul_one] using h.2

private lemma L_analytic (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (Lterm q a) ∧ DifferentiableAt ℂ (fun z => ∑' n : ℕ,Lterm q z n) a :=
  L_family q a hq ha (fun n => n+1)

private lemma B_summable (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (Bterm q a) := (L_family q a hq ha id).1

private lemma W_analytic (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (Wterm q a) ∧ DifferentiableAt ℂ (fun z => ∑' n : ℕ,Wterm q z n) a := by
  let w : ℕ → ℂ := fun n => fp q (Q q) n*(Q q)^n
  obtain ⟨K,hK⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (Q q) (disk q hq)
  have hw : Summable w := by
    apply ((summable_geometric_of_lt_one (norm_nonneg (Q q)) (disk q hq)).mul_left K).of_norm_bounded
    intro n
    simp only [w,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (pow_nonneg (norm_nonneg q) 2) n)
  have hs : Summable (fun n : ℕ => ‖w n‖*(1:ℝ)^(n+1)) := by simpa only [one_pow,mul_one] using hw.norm
  have h := fam_analytic (Q q) (disk q hq) w (X q) (Y q) (fun _ => 1)
    id (fun _ => 0) false true a ha (fun z _ => X_diff q z) (Y_diff q)
    (fun _ _ => differentiableAt_const (1:ℂ)) 1 zero_le_one (by simp) hs
  have he : fam (Q q) w (X q) (Y q) (fun _ => 1)
      id (fun _ => 0) false true a = Wterm q a := by
    funext n
    simp only [fam,fac,if_true,Bool.false_eq_true,if_false,one_pow,mul_one,id_eq,
      tail,pow_zero,w,Wterm]
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact h.1
  · simpa only [fam,fac,if_true,Bool.false_eq_true,if_false,one_pow,mul_one,id_eq,
      tail,pow_zero,w,Wterm] using h.2

private lemma V_family (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (e j : ℕ → ℕ) (he : ∀ n, n^2 ≤ e n) :
    Summable (fun n : ℕ => ((Q q)^(e n)/fp q (Q q) (j n))*(a⁻¹)^(n+1)*
      tail (Q q) (Y q a) (j n)) ∧
    DifferentiableAt ℂ (fun z => ∑' n : ℕ,
      ((Q q)^(e n)/fp q (Q q) (j n))*(z⁻¹)^(n+1)*tail (Q q) (Y q z) (j n)) a := by
  let w : ℕ → ℂ := fun n => (Q q)^(e n)/fp q (Q q) (j n)
  let M : ℝ := ‖a⁻¹‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMnear : ∀ᶠ z : ℂ in 𝓝 a, ‖z⁻¹‖ ≤ M := by
    have hc := (hasDerivAt_inv ha).differentiableAt.continuousAt.norm
    have hlt : ‖a⁻¹‖ < M := by dsimp [M]; linarith
    filter_upwards [hc.tendsto.eventually (isOpen_Iio.mem_nhds hlt)] with z hz
    exact le_of_lt hz
  obtain ⟨K,hK⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q (Q q)
    (disk q hq) (qPochhammerInfinity_ne_zero_of_norm_lt_one q (Q q) hq (disk q hq))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hmajor : Summable (fun n : ℕ => (K*M)*(M^n*(‖q‖^2)^(n^2))) := by
    simpa only [Q,norm_pow] using
      (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square M (Q q) hM (disk q hq)).mul_left (K*M)
  have hs : Summable (fun n : ℕ => ‖w n‖*M^(n+1)) := by
    apply hmajor.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hM _))]
    simp only [w,div_eq_mul_inv,norm_mul,norm_pow,pow_succ M]
    have hp : (‖q‖^2)^(e n) ≤ (‖q‖^2)^(n^2) := by
      simpa only [Q,norm_pow] using
        (pow_le_pow_of_le_one (norm_nonneg (Q q)) (disk q hq).le (he n))
    calc
      _ ≤ (‖q‖^2)^(n^2)*K*(M^n*M) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hp (hK (j n)) (norm_nonneg _) (pow_nonneg (pow_nonneg (norm_nonneg q) 2) (n^2)))
          (mul_nonneg (pow_nonneg hM _) hM)
      _ = _ := by ring
  have h := fam_analytic (Q q) (disk q hq) w (Y q) (fun _ => 0) (fun z => z⁻¹)
    j (fun _ => 0) true false a ha (Y_diff q) (fun _ _ => differentiableAt_const (0:ℂ))
    (fun _ hz => (hasDerivAt_inv hz).differentiableAt) M hM hMnear hs
  have hfun : fam (Q q) w (Y q) (fun _ => 0) (fun z => z⁻¹)
      j (fun _ => 0) true false a =
      (fun n : ℕ => ((Q q)^(e n)/fp q (Q q) (j n))*(a⁻¹)^(n+1)*
        tail (Q q) (Y q a) (j n)) := by
    funext n
    simp only [fam,fac,if_true,Bool.false_eq_true,if_false,Upstream.finiteQPoch_zero,mul_one,w]
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact h.1
  · simpa only [fam,fac,if_true,Bool.false_eq_true,if_false,Upstream.finiteQPoch_zero,mul_one,w] using h.2

private lemma V_analytic (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (Vterm q a) ∧ DifferentiableAt ℂ (fun z => ∑' n : ℕ,Vterm q z n) a :=
  V_family q a hq ha (fun n => n*(n+1)) (fun n => n+1) (fun n => by nlinarith)

private lemma U_summable (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (Uterm q a) := (V_family q a hq ha (fun n => n^2) id (fun _ => le_rfl)).1

private lemma LC_diff (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    DifferentiableAt ℂ (LC q) a := by
  have h : DifferentiableAt ℂ (fun z : ℂ => 1+1/z) a :=
    (differentiableAt_const (1:ℂ)).add ((differentiableAt_const (1:ℂ)).div differentiableAt_id ha)
  exact h.mul (L_analytic q a hq ha).2

private lemma RC_diff (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    DifferentiableAt ℂ (RC q) a :=
  ((V_analytic q a hq ha).2.add (W_analytic q a hq ha).2).const_mul _

/-! Termwise telescopes for the two cleared expressions. -/

private lemma N_step (q : ℂ) (n : ℕ) :
    N q (n+1) = N q n*q*(1+q*(Q q)^n)*(1+(Q q)^(n+1)) := by
  unfold N
  rw [show 2*(n+1)=2*n+2 by omega,finiteQPoch_add_two, pow_succ q n,
    show q^(2*n)=(Q q)^n by rw [pow_mul],
    show q^(2*n+1)=q*(Q q)^n by rw [pow_succ',pow_mul]]
  rw [pow_succ (Q q) n]
  unfold Q
  ring

set_option maxHeartbeats 1000000 in
private lemma L_step (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Q q*(1+1/(a*Q q))*Lterm q (a*Q q) n -
        q*(1+1/a)*Lterm q a n =
      ((1-X q a)/a)*(Bterm q a n-Bterm q a (n+1)) := by
  unfold Lterm Bterm
  rw [tail_X_shift,tail_Y_shift q a hq0 ha,N_step,
    tail_step (Q q) (X q a) (disk q hq) (n+1),
    tail_step (Q q) (Y q a) (disk q hq) n]
  rw [pow_succ (Q q) n]
  generalize N q n = c
  generalize tail (Q q) (X q a) (n+2) = v
  generalize tail (Q q) (Y q a) (n+1) = w
  generalize (Q q)^n = t
  unfold X Y Q
  field_simp [ha,hq0] <;> ring

private lemma V_shift_scaled (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Q q*Vterm q (a*Q q) n =
      ((Q q)^(n^2)/fp q (Q q) (n+1))*(a⁻¹)^(n+1)*tail (Q q) (Y q a) n := by
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hp : Q q*((a*Q q)⁻¹)^(n+1)*(Q q)^(n*(n+1)) =
      (a⁻¹)^(n+1)*(Q q)^(n^2) := by
    have he : Q q*(Q q)^(n*(n+1)) = (Q q)^(n+1)*(Q q)^(n^2) := by
      rw [← pow_succ',← pow_add]
      congr 1 <;> ring
    rw [mul_inv,mul_pow,← inv_pow]
    calc
      _ = (a⁻¹)^(n+1)*(((Q q)^(n+1))⁻¹*(Q q*(Q q)^(n*(n+1)))) := by ring
      _ = _ := by rw [he]; field_simp [pow_ne_zero (n+1) hQ0]
  unfold Vterm
  rw [tail_Y_shift q a hq0 ha]
  calc
    _ = (Q q*((a*Q q)⁻¹)^(n+1)*(Q q)^(n*(n+1))) *
        (tail (Q q) (Y q a) n/fp q (Q q) (n+1)) := by ring
    _ = _ := by rw [hp]; ring

set_option maxHeartbeats 1000000 in
private lemma V_step (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Q q*Vterm q (a*Q q) n-q*Vterm q a n =
      Uterm q a n-Uterm q a (n+1) := by
  have hpn := finiteQPoch_ne_zero_of_norm_lt_one q (Q q) hq (disk q hq) n
  have hpn' := finiteQPoch_ne_zero_of_norm_lt_one q (Q q) hq (disk q hq) (n+1)
  have hfac : 1-q*(Q q)^n ≠ 0 := by
    intro h
    apply hpn'
    rw [Upstream.finiteQPoch_succ,h,mul_zero]
  rw [V_shift_scaled q a hq0 ha]
  unfold Vterm Uterm
  have he1 : (Q q)^(n*(n+1))=(Q q)^(n^2)*(Q q)^n := by
    rw [← pow_add]; congr 1 <;> ring
  have he2 : (Q q)^((n+1)^2)=(Q q)^(n^2)*(Q q)^n*(Q q)^n*Q q := by
    rw [show (n+1)^2=n^2+n+n+1 by ring,pow_succ (Q q) (n^2+n+n),
      pow_add (Q q) (n^2+n) n,pow_add (Q q) (n^2) n]
  rw [he1,he2,pow_succ (a⁻¹) (n+1),
    tail_step (Q q) (Y q a) (disk q hq) n,
    Upstream.finiteQPoch_succ q (Q q) n]
  generalize fp q (Q q) n = p at hpn ⊢
  generalize (Q q)^(n^2) = v
  generalize (Q q)^n = t at hfac ⊢
  generalize (a⁻¹)^(n+1) = c
  generalize tail (Q q) (Y q a) (n+1) = w
  unfold Y Q
  field_simp [ha,hpn,hfac] <;> ring

set_option maxHeartbeats 1000000 in
private lemma W_step (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    Q q*Wterm q (a*Q q) n-q*Wterm q a n =
      Zterm q a (n+1)-Zterm q a n := by
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hY : ip (Y q (a*Q q)) (Q q) =
      (1-Y q a/(Q q))*ip (Y q a) (Q q) := by
    rw [Y_shift q a hq0 ha,head (Q q) (Y q a/(Q q)) (disk q hq),
      div_mul_cancel₀ _ hQ0]
  have hscale : Q q*(1-Y q a/(Q q)) = -Y q a*(1-X q a) := by
    unfold X Y Q
    field_simp [ha,hq0] <;> ring
  have hp := finiteQPoch_parameter_shift (X q a) (Q q) n
  have hW : Q q*Wterm q (a*Q q) n =
      -Y q a*(1-X q a*(Q q)^n)*Wterm q a n := by
    unfold Wterm
    rw [X_shift,hY]
    calc
      _ = (Q q*(1-Y q a/(Q q))) * fp (X q a*Q q) (Q q) n *
          (fp q (Q q) n*(Q q)^n*ip (Y q a) (Q q)) := by ring
      _ = _ := by rw [hscale,show -Y q a*(1-X q a)*fp (X q a*Q q) (Q q) n =
        -Y q a*((1-X q a)*fp (X q a*Q q) (Q q) n) by ring,hp]; ring
  rw [hW]
  unfold Wterm Zterm
  rw [Upstream.finiteQPoch_succ (X q a) (Q q) n,Upstream.finiteQPoch_succ q (Q q) n]
  generalize fp q (Q q) n = p
  generalize fp (X q a) (Q q) n = v
  generalize ip (Y q a) (Q q) = w
  generalize (Q q)^n = t
  unfold X Y
  field_simp [ha] <;> ring

private lemma scaled_sub {f g : ℕ → ℂ} (hf : Summable f) (hg : Summable g) (s t : ℂ) :
    s*(∑' n : ℕ,f n)-t*(∑' n : ℕ,g n) =
      ∑' n : ℕ,(s*f n-t*g n) := by
  rw [(hf.mul_left s).tsum_sub (hg.mul_left t),tsum_mul_left,tsum_mul_left]

private lemma telescoping_zero (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ,(f n-f (n+1))) = f 0 := by
  have hs : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 hf
  rw [hf.tsum_sub hs]
  have h := hf.tsum_eq_zero_add
  linear_combination h

private lemma telescoping_limit (f : ℕ → ℂ) (l : ℂ)
    (hs : Summable (fun n => f (n+1)-f n)) (hl : Tendsto f atTop (𝓝 l)) :
    (∑' n : ℕ,(f (n+1)-f n)) = l-f 0 := by
  have hfinite (k : ℕ) : (∑ n ∈ Finset.range k, (f (n+1)-f n)) = f k-f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have ht := hs.hasSum.tendsto_sum_nat
  simp only [hfinite] at ht
  exact tendsto_nhds_unique ht (hl.sub_const (f 0))

private lemma LC_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    Q q*LC q (a*Q q)-q*LC q a=P q a/a := by
  have ha' := mul_ne_zero ha (pow_ne_zero 2 hq0)
  unfold LC
  rw [← mul_assoc,← mul_assoc,scaled_sub (L_analytic q _ hq ha').1 (L_analytic q a hq ha).1]
  calc
    _ = ∑' n : ℕ,(((1-X q a)/a)*(Bterm q a n-Bterm q a (n+1))) :=
      tsum_congr (L_step q a hq hq0 ha)
    _ = ((1-X q a)/a)*Bterm q a 0 := by
      rw [tsum_mul_left,telescoping_zero _ (B_summable q a hq ha)]
    _ = _ := by
      have hN0 : N q 0 = 1 := by
        change fp (-q) q 0 * q^0 = 1
        rw [Upstream.finiteQPoch_zero,pow_zero,mul_one]
      simp only [Bterm,hN0,pow_zero,one_mul,zero_add,tail,mul_one,P]
      have hh := head (Q q) (X q a) (disk q hq)
      rw [pow_one,hh]
      ring

private lemma RC_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    Q q*RC q (a*Q q)-q*RC q a=P q a/a := by
  have ha' := mul_ne_zero ha (pow_ne_zero 2 hq0)
  have hv := (V_analytic q a hq ha).1
  have hv' := (V_analytic q _ hq ha').1
  have hw := (W_analytic q a hq ha).1
  have hw' := (W_analytic q _ hq ha').1
  have hV : Q q*(∑' n : ℕ,Vterm q (a*Q q) n)-q*(∑' n : ℕ,Vterm q a n)=Uterm q a 0 := by
    rw [scaled_sub hv' hv]
    calc
      _ = ∑' n : ℕ,(Uterm q a n-Uterm q a (n+1)) := tsum_congr (V_step q a hq hq0 ha)
      _ = _ := telescoping_zero _ (U_summable q a hq ha)
  have hsZ : Summable (fun n => Zterm q a (n+1)-Zterm q a n) :=
    ((hw'.mul_left (Q q)).sub (hw.mul_left q)).congr (W_step q a hq hq0 ha)
  have hlZ : Tendsto (Zterm q a) atTop (𝓝 (a⁻¹*ip (Y q a) (Q q)*
      ip (X q a) (Q q)*ip q (Q q))) := by
    unfold Zterm
    exact ((tendsto_finiteQPoch_atTop (X q a) (Q q) (disk q hq)).const_mul
      (a⁻¹*ip (Y q a) (Q q))).mul (tendsto_finiteQPoch_atTop q (Q q) (disk q hq))
  have hW : Q q*(∑' n : ℕ,Wterm q (a*Q q) n)-q*(∑' n : ℕ,Wterm q a n)=
      a⁻¹*ip (Y q a) (Q q)*ip (X q a) (Q q)*ip q (Q q)-Zterm q a 0 := by
    rw [scaled_sub hw' hw]
    calc
      _ = ∑' n : ℕ,(Zterm q a (n+1)-Zterm q a n) := tsum_congr (W_step q a hq hq0 ha)
      _ = _ := telescoping_limit _ _ hsZ hlZ
  have h0 : Uterm q a 0=Zterm q a 0 := by
    simp [Uterm,Zterm,tail,Upstream.finiteQPoch_zero]
  unfold RC
  calc
    _ = ip (-q) q*((Q q*(∑' n : ℕ,Vterm q (a*Q q) n)-q*(∑' n : ℕ,Vterm q a n))+
      (Q q*(∑' n : ℕ,Wterm q (a*Q q) n)-q*(∑' n : ℕ,Wterm q a n))) := by ring
    _ = ip (-q) q*(a⁻¹*ip (Y q a) (Q q)*ip (X q a) (Q q)*ip q (Q q)) := by
      rw [hV,hW,h0]; ring
    _ = (ip (-q) q*ip q (Q q))*(P q a/a) := by unfold P; ring
    _ = _ := by rw [ip_cancel q hq,one_mul]

/-! The homogeneous difference has no nonzero holomorphic solution on C*. -/

private def D (q a : ℂ) : ℂ := LC q a-RC q a

private lemma D_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    D q (a*Q q)=D q a/q := by
  apply (eq_div_iff hq0).mpr
  apply mul_right_cancel₀ hq0
  have hL := LC_shift q a hq hq0 ha
  have hR := RC_shift q a hq hq0 ha
  unfold D Q at *
  linear_combination hL-hR

private lemma LC_eq_RC (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    LC q a=RC q a := by
  let f : ℂ → ℂ := fun z => z*D q (z^2)
  have hd (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ f z := by
    have h := (LC_diff q (z^2) hq (pow_ne_zero 2 hz)).sub
      (RC_diff q (z^2) hq (pow_ne_zero 2 hz))
    change DifferentiableAt ℂ (D q) (z^2) at h
    have hg : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := differentiableAt_id.pow 2
    have h2 := h.comp z hg
    exact differentiableAt_id.mul h2
  have hp (z : ℂ) (hz : z ≠ 0) : f (q*z)=f z := by
    dsimp [f]
    rw [show (q*z)^2=z^2*Q q by unfold Q; ring,
      D_shift q (z^2) hq hq0 (pow_ne_zero 2 hz)]
    field_simp [hq0] <;> ring
  obtain ⟨c,hc⟩ := RNotes.PartIII.Chapter02.Entry_2_1_2.GDup.qperiodic_holomorphic_const212
    q hq hq0 f hd hp
  have hodd : f (-1) = -f 1 := by dsimp [f]; norm_num
  have hc0 : c=0 := by
    rw [hc (-1) (by norm_num),hc 1 one_ne_zero] at hodd
    linear_combination (1/2:ℂ)*hodd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
  have hz0 : z ≠ 0 := by intro he; apply ha; rw [← hz,he]; norm_num
  have h := hc z hz0
  rw [hc0] at h
  change z*D q (z^2)=0 at h
  rw [hz] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hz0)

/-! The base-two Heine transformation supplies the remaining unilateral sum. -/

private def S (q a : ℂ) : ℂ := ∑' n : ℕ,fp q (Q q) n*fp (X q a) (Q q) n*(Q q)^n
private def T (q a : ℂ) : ℂ := ∑' n : ℕ,fp (-q) q n*q^n*tail (Q q) (X q a) (n+1)

private lemma heine_cleared (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    T q a=ip (-q) q*S q a := by
  have h := RNotes.PartII.Chapter01.Heine.transformation_extended
    (X q a) q 0 q (Q q) hq hq hq0 (disk q hq)
  have hL : RNotes.PartII.Chapter01.Heine.extendedLeftSeries (X q a) q 0 q (Q q)=S q a := by
    unfold RNotes.PartII.Chapter01.Heine.extendedLeftSeries S
    apply tsum_congr
    intro n
    unfold RNotes.PartII.Chapter01.Heine.extendedLeftTerm
    have hh : fp q q (2*n)=fp q (Q q) n*fp (Q q) (Q q) n := by
      simpa only [← pow_two q] using finiteQPoch_even_odd q q n
    have hden : fp (Q q) (Q q) n ≠ 0 :=
      finiteQPoch_ne_zero_of_norm_lt_one (Q q) (Q q) (disk q hq) (disk q hq) n
    have hcancel :
        fp (X q a) (Q q) n * (fp q (Q q) n * fp (Q q) (Q q) n) /
          fp (Q q) (Q q) n = fp (X q a) (Q q) n * fp q (Q q) n :=
      (div_eq_iff hden).2 (by ring)
    rw [hh,zero_mul,ip_zero_param]
    simp only [hcancel,mul_one]
    exact congrArg (fun z : ℂ => z * (Q q)^n)
      (mul_comm (fp (X q a) (Q q) n) (fp q (Q q) n))
  have hR : RNotes.PartII.Chapter01.Heine.extendedRightSeries (X q a) q 0 q (Q q)=T q a := by
    unfold RNotes.PartII.Chapter01.Heine.extendedRightSeries T
    apply tsum_congr
    intro n
    unfold RNotes.PartII.Chapter01.Heine.extendedRightTerm tail
    have hden : fp q q n ≠ 0 :=
      finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
    have hcancel : fp q q n * fp (-q) q n / fp q q n = fp (-q) q n :=
      (div_eq_iff hden).2 (by ring)
    rw [zero_div,fp_zero_param,← fp_mul_neg q q n,pow_succ' (Q q) n]
    simp only [one_mul,hcancel] <;> ring
  rw [hL,hR,← qPochhammerInfinity_mul_neg q q hq] at h
  apply mul_left_cancel₀ (eulerPochhammerInfinity_ne_zero q hq)
  calc
    _ = ip q q*ip (-q) q*S q a := h.symm
    _ = _ := by ring

private lemma X_ne (q a : ℂ) (hq : ‖q‖ < 1)
    (h : ∀ k : ℕ, 1-a*q^(2*k+1) ≠ 0) : ip (X q a) (Q q) ≠ 0 := by
  apply qPochhammerInfinity_ne_zero _ _ (disk q hq)
  intro k
  unfold qPochhammerFactor X Q
  have he : (a*q)*(q^2)^k=a*q^(2*k+1) := by
    rw [← pow_mul q 2 k,pow_succ' q (2*k)]
    ring
  rw [he]
  exact h k

private lemma Y_ne (q a : ℂ) (hq : ‖q‖ < 1)
    (h : ∀ k : ℕ, 1-q^(2*k+1)/a ≠ 0) : ip (Y q a) (Q q) ≠ 0 := by
  apply qPochhammerInfinity_ne_zero _ _ (disk q hq)
  intro k
  unfold qPochhammerFactor Y
  have he : (q/a)*(Q q)^k=q^(2*k+1)/a := by
    change (q/a)*(q^2)^k=q^(2*k+1)/a
    rw [← pow_mul q 2 k,pow_succ' q (2*k)]
    ring
  rw [he]
  exact h k

private lemma zero_case (a : ℂ) (ha : a ≠ 0) :
    RNotes.PartI.Chapter12.entry_12_4_5 0 a := by
  unfold RNotes.PartI.Chapter12.entry_12_4_5
  intro _
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,neg_zero,
    fp_zero_param,ip_zero_param,one_mul,mul_one,div_one]
  have h1 : (∑' n : ℕ,(0:ℂ)^n)=1 := by
    rw [tsum_eq_single (0:ℕ)]
    · simp
    · intro n hn; exact zero_pow hn
  have h2 : (∑' n : ℕ,a^(-(n+1:ℤ))*(0:ℂ)^(2*n*(n+1)))=a⁻¹ := by
    rw [tsum_eq_single (0:ℕ)]
    · simp
    · intro n hn
      have he : 2*n*(n+1) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by decide) hn) (by omega)
      rw [zero_pow he,mul_zero]
  rw [h1,h2]
  simp [div_eq_mul_inv,add_comm]

set_option maxHeartbeats 1500000 in
/-- Entry 12.4.5: `entry_12_4_5` holds for all parameters. -/
theorem entry_12_4_5 (q a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_5 q a := by
  by_cases hq0 : q=0
  · subst q
    intro h
    exact zero_case a h.2.1 h
  unfold RNotes.PartI.Chapter12.entry_12_4_5
  rintro ⟨hq,ha,hden⟩
  change ‖q‖ < 1 at hq
  have hQ := disk q hq
  have hx := X_ne q a hq (fun k => (hden k).1)
  have hy := Y_ne q a hq (fun k => (hden k).2)
  have hp : P q a ≠ 0 := mul_ne_zero hx hy
  have hL : LC q a = P q a*((1+1/a)*(∑' n : ℕ,
      fp (-q) q (2*n)*q^n/(fp (X q a) (Q q) (n+1)*fp (Y q a) (Q q) (n+1)))) := by
    unfold LC
    have he : (∑' n : ℕ,Lterm q a n) = P q a*(∑' n : ℕ,
      fp (-q) q (2*n)*q^n/(fp (X q a) (Q q) (n+1)*fp (Y q a) (Q q) (n+1))) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      unfold Lterm N P
      rw [tail_eq_div _ _ hQ hx,tail_eq_div _ _ hQ hy]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [he]; ring
  have hV : (∑' n : ℕ,Vterm q a n)=ip (Y q a) (Q q)*
      (∑' n : ℕ,a^(-(n+1:ℤ))*q^(2*n*(n+1))/
        (fp (Y q a) (Q q) (n+1)*fp q (Q q) (n+1))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold Vterm
    rw [tail_eq_div _ _ hQ hy,show -(n+1:ℤ)=-((n+1:ℕ):ℤ) by push_cast <;> ring,
      zpow_neg,zpow_natCast,← inv_pow,show (Q q)^(n*(n+1))=q^(2*n*(n+1)) by
        rw [← pow_mul]; congr 1 <;> ring]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hW : (∑' n : ℕ,Wterm q a n)=ip (Y q a) (Q q)*S q a := by
    unfold S
    rw [← tsum_mul_left]
    exact tsum_congr (fun n => by unfold Wterm; ring)
  have hT : T q a=ip (X q a) (Q q)*
      (∑' n : ℕ,fp (-q) q n*q^n/fp (X q a) (Q q) (n+1)) := by
    unfold T
    rw [← tsum_mul_left]
    exact tsum_congr (fun n => by rw [tail_eq_div _ _ hQ hx]; ring)
  have h := LC_eq_RC q a hq hq0 ha
  rw [hL,RC,hV,hW] at h
  have hH := heine_cleared q a hq hq0
  rw [hT] at hH
  apply mul_left_cancel₀ hp
  change P q a*((1+1/a)*(∑' n : ℕ,
    fp (-q) q (2*n)*q^n/(fp (X q a) (Q q) (n+1)*fp (Y q a) (Q q) (n+1)))) =
    P q a*(ip (-q) q/ip (X q a) (Q q)*
      (∑' n : ℕ,a^(-(n+1:ℤ))*q^(2*n*(n+1))/
        (fp (Y q a) (Q q) (n+1)*fp q (Q q) (n+1)))+
      (∑' n : ℕ,fp (-q) q n*q^n/fp (X q a) (Q q) (n+1)))
  rw [h]
  unfold P
  have alg (u v w A s t : ℂ) (hu : u ≠ 0) (he : u*t=w*s) :
      w*(v*A+v*s)=u*v*(w/u*A+t) := by
    calc
      _ = w*v*A+v*(w*s) := by ring
      _ = w*v*A+v*(u*t) := by rw [← he]
      _ = _ := by field_simp [hu] <;> ring
  exact alg _ _ _ _ _ _ hx hH

end

end RNotes.PartI.Chapter12.Entry_12_4_5


