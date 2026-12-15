-- Prove2me | Definitions.hex_f2.hex_8d.Def_RNotes_P2M_PartI_entry_13_6_1_product_coeff_r3
-- name    : RNotes_P2M_PartI_entry_13_6_1_product_coeff_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:05:16.298157+00:00
-- url     : https://prove2.me/theorems/f28d5043-ce69-5467-bbdf-b0a7eda3bc2a
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_6_1_product_coeff
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_6_1_product_coeff` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_6_1_product_coeff of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_07.hex_b9.Def_RNotes_P2M_PartI_entry_13_6_1_product_branch_r3
import Definitions.hex_f8.hex_9f.Def_RNotes_P2M_PartI_entry_13_6_1_product_faa_r3
import Definitions.hex_8e.hex_7b.Def_RNotes_P2M_PartI_entry_13_6_1_product_kinf_r3
import Definitions.hex_5c.hex_48.Def_RNotes_P2M_PartI_theorem_13_5_1_formal_r3
import Definitions.hex_10.hex_e1.Def_RamanujanLostNotebook_PartI_ch13_ch13Omega
import Definitions.hex_d5.hex_1c.Def_RNotes_P2M_PartI_theorem_13_5_1_unique_r3
import Definitions.hex_03.hex_51.Def_RNotes_P2M_PartI_theorem_13_6_1_aux_r3
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Part E of `entry_13_6_1_product`: Taylor coefficients of the branch `w`, the
identification `yw = ch13Y`, and the value of `ch13Omega`.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology NNReal

noncomputable section

/-- The Taylor coefficient of `w^n` at 0. -/
def e1361A (q : ℝ) (n : ℤ) (j : ℕ) : ℂ :=
  iteratedDeriv j (fun z : ℂ => e1361w (q:ℂ) z ^ n) 0 / (Nat.factorial j : ℂ)

/-- The Taylor coefficient of `w` at 0. -/
def e1361cw (q : ℝ) (i : ℕ) : ℂ :=
  iteratedDeriv i (e1361w (q:ℂ)) 0 / (Nat.factorial i : ℂ)

/-- The coefficient sequence `yw` read off from `w`. -/
def e1361yw (q : ℝ) (i : ℕ) : ℂ :=
  if i = 0 then 0 else -(iteratedDeriv i (e1361w (q:ℂ)) 0 / (Nat.factorial i : ℂ))

/-- The summand of the bilateral series `G`. -/
def e1361gfun (q : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  (-1:ℂ)^n * e1361w (q:ℂ) z ^ n * e1361F (q:ℂ) n z

/-- The bilateral sum `G(z) = Σ_n g_n(z)`. -/
def e1361G (q : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, e1361gfun q n z

/-- The uniform majorant for the summands of `G` on the disc. -/
def e1361majorant (M : ℝ) : ℤ → ℝ
  | n => if h : 0 ≤ n then M * e1361alpha n.toNat
         else M * (25/12) * (25/72)^((-n-1).toNat)

lemma e1361majorant_nat (M : ℝ) (n : ℕ) :
    e1361majorant M (n:ℤ) = M * e1361alpha n := by
  unfold e1361majorant
  rw [dif_pos (by exact_mod_cast Nat.zero_le n)]
  simp

lemma e1361majorant_neg (M : ℝ) (m : ℕ) :
    e1361majorant M (-((m+1:ℕ):ℤ)) = M * (25/12) * (25/72)^m := by
  unfold e1361majorant
  rw [dif_neg (by omega : ¬ (0:ℤ) ≤ -((m+1:ℕ):ℤ))]
  have hidx : (-(-((m+1:ℕ):ℤ)) - 1) = (m:ℤ) := by omega
  rw [hidx, Int.toNat_natCast]

/-- D4a: `w^0 = 1`, so its Taylor coefficients are `1, 0, 0, …`. -/
lemma e1361A_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (j : ℕ) :
    e1361A q 0 j = if j = 0 then 1 else 0 := by
  unfold e1361A
  have hfun : (fun z : ℂ => e1361w (q:ℂ) z ^ (0:ℤ)) = fun _ => 1 := by
    funext z; simp
  rw [hfun, iteratedDeriv_const]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- D4b: the Taylor coefficients of `w^(n+1) = w^n * w` satisfy the Leibniz recursion. -/
lemma e1361A_step (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (n : ℤ) (N : ℕ) :
    e1361A q (n+1) N = ∑ j ∈ Finset.range (N+1), e1361A q n j * e1361cw q (N-j) := by
  have hw_ne : ∀ z ∈ Metric.ball (0:ℂ) (1/4), e1361w (q:ℂ) z ≠ 0 :=
    fun z hz => e1361w_ne q hq0 hq1 z hz
  have hw_diff : DifferentiableOn ℂ (e1361w (q:ℂ)) (Metric.ball 0 (1/4)) :=
    e1361w_diff q hq0 hq1
  have hw_pow_diff : DifferentiableOn ℂ (fun z : ℂ => e1361w (q:ℂ) z ^ n)
      (Metric.ball 0 (1/4)) :=
    hw_diff.zpow (Or.inl hw_ne)
  have h0nhds : Metric.ball (0:ℂ) (1/4) ∈ 𝓝 (0:ℂ) :=
    Metric.ball_mem_nhds _ (by norm_num)
  have hw_cd : ContDiffAt ℂ N (e1361w (q:ℂ)) 0 :=
    (hw_diff.contDiffOn Metric.isOpen_ball).contDiffAt h0nhds
  have hpow_cd : ContDiffAt ℂ N (fun z : ℂ => e1361w (q:ℂ) z ^ n) 0 :=
    (hw_pow_diff.contDiffOn Metric.isOpen_ball).contDiffAt h0nhds
  have heq : (fun z : ℂ => e1361w (q:ℂ) z ^ (n+1))
      =ᶠ[𝓝 (0:ℂ)] (fun z => e1361w (q:ℂ) z ^ n * e1361w (q:ℂ) z) := by
    filter_upwards [h0nhds] with z hz
    exact zpow_add_one₀ (hw_ne z hz) n
  have hder : iteratedDeriv N (fun z : ℂ => e1361w (q:ℂ) z ^ (n+1)) 0
      = iteratedDeriv N (fun z => e1361w (q:ℂ) z ^ n * e1361w (q:ℂ) z) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq N heq
  unfold e1361A e1361cw
  rw [hder]
  rw [show (fun z : ℂ => e1361w (q:ℂ) z ^ n * e1361w (q:ℂ) z)
        = ((fun z : ℂ => e1361w (q:ℂ) z ^ n) * e1361w (q:ℂ)) from rfl]
  rw [iteratedDeriv_mul hpow_cd hw_cd, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hNf : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hjf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hjNf : (Nat.factorial (N-j) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N-j)
  have hchoose : (N.choose j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (N-j) : ℂ)
      = (Nat.factorial N : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
  field_simp
  rw [← hchoose]
  ring

/-- D5: the recursion with `e1361c yw = cw` identifies `A` with `e1361B yw`. -/
lemma e1361A_eq_B (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (n : ℤ) (j : ℕ) :
    e1361A q n j = e1361B (e1361yw q) n j := by
  have hcw0 : e1361cw q 0 = 1 := by
    unfold e1361cw
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact e1361w_zero q hq0 hq1
  have hc : e1361c (e1361yw q) = e1361cw q := by
    funext i
    unfold e1361c e1361yw
    by_cases hi : i = 0
    · subst hi
      simp only [if_true, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero]
      exact hcw0.symm
    · simp only [hi, if_false, neg_neg]
      unfold e1361cw
      rfl
  have hXY0 : (fun j => e1361A q 0 j) = (fun j => e1361B (e1361yw q) 0 j) := by
    funext j
    rw [e1361A_zero q hq0 hq1 j, e1361B_zero]
  have hX : ∀ n : ℤ, ∀ N : ℕ,
      e1361A q (n+1) N = ∑ j ∈ Finset.range (N+1), e1361A q n j * e1361c (e1361yw q) (N-j) := by
    intro n N
    rw [e1361A_step q hq0 hq1 n N, hc]
  have hY : ∀ n : ℤ, ∀ N : ℕ,
      e1361B (e1361yw q) (n+1) N =
        ∑ j ∈ Finset.range (N+1), e1361B (e1361yw q) n j * e1361c (e1361yw q) (N-j) :=
    fun n N => e1361B_step (e1361yw q) n N
  have hEq := e1361conv_unique (e1361c (e1361yw q)) (by rw [hc]; exact hcw0)
    (fun n j => e1361A q n j) (fun n j => e1361B (e1361yw q) n j) hXY0 hX hY
  exact congrFun (congrFun hEq n) j

/-- D6a: `e1361F Q n` is entire. -/
lemma e1361F_differentiable (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℤ) :
    Differentiable ℂ (e1361F Q n) := by
  have hball : ∀ ρ : ℝ, 0 < ρ →
      DifferentiableOn ℂ (e1361F Q n) (Metric.ball (0:ℂ) ρ) := by
    intro ρ hρ
    have hsum : Summable (fun r : ℕ => ‖e1361f Q n r‖ * ρ ^ r) := by
      have h := e1361F_summable Q hQ n (ρ : ℂ)
      refine h.congr (fun r => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun r z => e1361f Q n r * z^r) (U := Metric.ball (0:ℂ) ρ)
      hsum ?_ Metric.isOpen_ball ?_
    · intro r
      fun_prop
    · intro r z hz
      have hzρ : ‖z‖ < ρ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzρ.le r) (norm_nonneg _)
  rw [← differentiableOn_univ]
  have hunion : (⋃ m : ℕ, Metric.ball (0:ℂ) (m:ℝ)) = Set.univ := by
    ext z; constructor
    · intro _; exact trivial
    · intro _
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖z‖ < (m : ℝ) := exists_nat_gt ‖z‖
      exact Set.mem_iUnion.mpr ⟨m, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hm)⟩
  rw [← hunion]
  apply DifferentiableOn.iUnion_of_isOpen
  · intro m
    by_cases hm : m = 0
    · subst hm; simpa using differentiableOn_empty (𝕜 := ℂ) (f := e1361F Q n)
    · exact hball (m:ℝ) (by exact_mod_cast Nat.pos_of_ne_zero hm)
  · intro m; exact Metric.isOpen_ball

/-- D6b: Taylor coefficients of `e1361F Q n` at 0. -/
lemma e1361F_taylor (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℤ) (r : ℕ) :
    iteratedDeriv r (e1361F Q n) 0 / (Nat.factorial r : ℂ) =
      (-1:ℂ)^r * Q^(e1361Exp n r) / qPoch Q Q r := by
  have hdiff := e1361F_differentiable Q hQ n
  have han : AnalyticAt ℂ (e1361F Q n) 0 := hdiff.analyticAt 0
  have hp : HasFPowerSeriesAt (e1361F Q n)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k => iteratedDeriv k (e1361F Q n) 0 / (Nat.factorial k : ℂ))) 0 :=
    han.hasFPowerSeriesAt
  have hq : HasFPowerSeriesAt (e1361F Q n)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => e1361f Q n k)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards with z
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
    have hs : Summable (fun k : ℕ => e1361f Q n k * z^k) :=
      (e1361F_summable Q hQ n z).of_norm
    exact hs.hasSum.congr_fun (fun k => by rw [mul_comm])
  have heq := hp.eq_formalMultilinearSeries hq
  have hcoeff := congrFun (congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff) heq) r
  simpa [FormalMultilinearSeries.coeff_ofScalars, e1361f] using hcoeff

/-- Leibniz coefficient formula for `c * f * g`, with the constant factor kept outside. -/
lemma e1361coeff_const_mul (c : ℂ) {f g : ℂ → ℂ} {N : ℕ}
    (hf : ContDiffAt ℂ N f 0) (hg : ContDiffAt ℂ N g 0) :
    iteratedDeriv N ((fun z : ℂ => c * f z) * g) 0 / (Nat.factorial N : ℂ) =
      ∑ j ∈ Finset.range (N+1), c * (iteratedDeriv j f 0 / (Nat.factorial j : ℂ)) *
        (iteratedDeriv (N-j) g 0 / (Nat.factorial (N-j) : ℂ)) := by
  rw [iteratedDeriv_mul (contDiffAt_const.mul hf) hg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedDeriv_const_mul (n := j) c (hf.of_le (by exact_mod_cast hjle))]
  have hNf : (Nat.factorial N : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hjf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hjNf : (Nat.factorial (N-j) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N-j)
  have hchoose : (N.choose j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (N-j) : ℂ)
      = (Nat.factorial N : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
  field_simp
  rw [← hchoose]
  ring

/-- D7: Taylor coefficients of the summand `g_n` are `ch13FormalTerm`. -/
lemma e1361term_taylor (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) (n : ℤ) :
    iteratedDeriv N (e1361gfun q n) 0 / (Nat.factorial N : ℂ) =
      ch13FormalTerm (q:ℂ) (e1361yw q) N n := by
  have hq_norm : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; linarith
  have hw_ne : ∀ z ∈ Metric.ball (0:ℂ) (1/4), e1361w (q:ℂ) z ≠ 0 :=
    fun z hz => e1361w_ne q hq0 hq1 z hz
  have hw_diff : DifferentiableOn ℂ (e1361w (q:ℂ)) (Metric.ball 0 (1/4)) :=
    e1361w_diff q hq0 hq1
  have hw_pow_diff : DifferentiableOn ℂ (fun z : ℂ => e1361w (q:ℂ) z ^ n)
      (Metric.ball 0 (1/4)) :=
    hw_diff.zpow (Or.inl hw_ne)
  have h0nhds : Metric.ball (0:ℂ) (1/4) ∈ 𝓝 (0:ℂ) :=
    Metric.ball_mem_nhds _ (by norm_num)
  have hw_pow_cd : ContDiffAt ℂ N (fun z : ℂ => e1361w (q:ℂ) z ^ n) 0 :=
    (hw_pow_diff.contDiffOn Metric.isOpen_ball).contDiffAt h0nhds
  have hf_cd : ContDiffAt ℂ N (fun z : ℂ => (-1:ℂ)^n * e1361w (q:ℂ) z ^ n) 0 :=
    contDiffAt_const.mul hw_pow_cd
  have hg_cd : ContDiffAt ℂ N (e1361F (q:ℂ) n) 0 :=
    (e1361F_differentiable (q:ℂ) hq_norm n).contDiff.contDiffAt
  have hfun : e1361gfun q n
      = (fun z : ℂ => (-1:ℂ)^n * e1361w (q:ℂ) z ^ n) * e1361F (q:ℂ) n := rfl
  rw [hfun, e1361coeff_const_mul ((-1:ℂ)^n) hw_pow_cd hg_cd]
  have hA : ∀ j : ℕ, iteratedDeriv j (fun z : ℂ => e1361w (q:ℂ) z ^ n) 0
        / (Nat.factorial j : ℂ) = e1361B (e1361yw q) n j := by
    intro j
    rw [show iteratedDeriv j (fun z : ℂ => e1361w (q:ℂ) z ^ n) 0 / (Nat.factorial j : ℂ)
          = e1361A q n j from rfl]
    exact e1361A_eq_B q hq0 hq1 n j
  have hF : ∀ j : ℕ, iteratedDeriv j (e1361F (q:ℂ) n) 0 / (Nat.factorial j : ℂ)
        = (-1:ℂ)^j * (q:ℂ)^(e1361Exp n j) / qPoch (q:ℂ) (q:ℂ) j := by
    intro j
    exact e1361F_taylor (q:ℂ) hq_norm n j
  unfold ch13FormalTerm
  apply Finset.sum_congr rfl
  intro j hj
  rw [hA j, hF (N-j)]
  unfold e1361B
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [pow_add]
  unfold e1361Exp
  ring

/-- `(3/4)^r ≤ ‖(q;q)_r‖` for `0 < q < 1/4`. -/
lemma e1361_qPoch_self_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (r : ℕ) :
    (3/4:ℝ)^r ≤ ‖qPoch (q:ℂ) (q:ℂ) r‖ := by
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hfac : ∀ k ∈ Finset.range r, (3/4:ℝ) ≤ ‖(1 - (q:ℂ) * (q:ℂ)^k : ℂ)‖ := by
    intro k hk
    have hlt : ‖(q:ℂ) * (q:ℂ)^k‖ < 1/4 := by
      rw [norm_mul, norm_pow]
      have hQle : ‖(q:ℂ)‖ ≤ 1 := by linarith
      calc ‖(q:ℂ)‖ * ‖(q:ℂ)‖^k ≤ ‖(q:ℂ)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) (norm_nonneg _) hQle) (norm_nonneg _)
        _ = ‖(q:ℂ)‖ := mul_one _
        _ < 1/4 := hQ1
    have h : 1 - ‖(q:ℂ) * (q:ℂ)^k‖ ≤ ‖(1 - (q:ℂ) * (q:ℂ)^k : ℂ)‖ := by
      simpa using norm_sub_norm_le (1:ℂ) ((q:ℂ) * (q:ℂ)^k)
    linarith
  rw [qPoch, norm_prod]
  calc (3/4:ℝ)^r = ∏ k ∈ Finset.range r, (3/4:ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range r, ‖(1 - (q:ℂ) * (q:ℂ)^k : ℂ)‖ :=
        Finset.prod_le_prod (fun k _ => by norm_num) hfac

/-- D8: the bilateral series `G` has Taylor coefficients equal to the sum of the
Taylor coefficients of the summands. -/
lemma e1361sum_taylor (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) :
    HasSum (fun n : ℤ => iteratedDeriv N (e1361gfun q n) 0)
      (iteratedDeriv N (e1361G q) 0) := by
  have hq_norm : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; linarith
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  -- (1) a uniform bound on `F_0` on the disc.
  have hF0 : ∀ z ∈ Metric.ball (0:ℂ) (1/4), ‖e1361F (q:ℂ) 0 z‖ ≤ 3/2 := by
    intro z hz
    have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsumm : Summable (fun r : ℕ => ‖e1361f (q:ℂ) 0 r * z^r‖) :=
      e1361F_summable (q:ℂ) hq_norm 0 z
    have hnorm : ‖e1361F (q:ℂ) 0 z‖ ≤ ∑' r : ℕ, ‖e1361f (q:ℂ) 0 r * z^r‖ := by
      unfold e1361F
      exact norm_tsum_le_tsum_norm hsumm
    have hterm : ∀ r : ℕ, ‖e1361f (q:ℂ) 0 r * z^r‖ ≤ (1/3:ℝ)^r := by
      intro r
      have hqpow : ‖(q:ℂ)‖^(e1361Exp 0 r) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) hq_norm.le
      have hzpow : ‖z‖^r ≤ (1/4:ℝ)^r := pow_le_pow_left₀ (norm_nonneg _) hz'.le r
      have hden : (3/4:ℝ)^r ≤ ‖qPoch (q:ℂ) (q:ℂ) r‖ :=
        e1361_qPoch_self_bound q hq0 hq1 r
      have hn : ‖e1361f (q:ℂ) 0 r * z^r‖
          = ‖(q:ℂ)‖^(e1361Exp 0 r) * ‖z‖^r / ‖qPoch (q:ℂ) (q:ℂ) r‖ := by
        unfold e1361f
        simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        ring
      rw [hn]
      calc ‖(q:ℂ)‖^(e1361Exp 0 r) * ‖z‖^r / ‖qPoch (q:ℂ) (q:ℂ) r‖
          ≤ 1 * (1/4:ℝ)^r / (3/4:ℝ)^r :=
            div_le_div₀ (by positivity)
              (mul_le_mul hqpow hzpow (by positivity) (by norm_num))
              (by positivity) hden
        _ = (1/3:ℝ)^r := by
            rw [one_mul, ← div_pow]
            norm_num
    calc ‖e1361F (q:ℂ) 0 z‖
        ≤ ∑' r : ℕ, ‖e1361f (q:ℂ) 0 r * z^r‖ := hnorm
      _ ≤ ∑' r : ℕ, (1/3:ℝ)^r :=
          hsumm.tsum_le_tsum hterm
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 3/2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
  -- (2) termwise bounds on the positive and negative half.
  have hpos : ∀ n : ℕ, ∀ z ∈ Metric.ball (0:ℂ) (1/4),
      ‖e1361gfun q (n:ℤ) z‖ ≤ (3/2) * e1361alpha n := by
    intro n z hz
    have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hwb : ‖e1361w (q:ℂ) z‖ ≤ 3/2 := (e1361w_bounds q hq0 hq1 z hz).2
    have hclosed := e1361F_closed_pos (q:ℂ) hq_norm z hz' n
    have hden : (15/16:ℝ)^n ≤ ‖qPoch (z*(q:ℂ)) (q:ℂ) n‖ :=
      e1361_qPoch_bound (q:ℂ) z hq_norm hQ1 hz n
    have hFbound : ‖e1361F (q:ℂ) (n:ℤ) z‖ ≤ ‖(q:ℂ)‖^(n*n+n) * (3/2) / (15/16)^n := by
      rw [hclosed]
      have hnorm : ‖(q:ℂ)^(n*n+n) * e1361F (q:ℂ) 0 z / qPoch (z*(q:ℂ)) (q:ℂ) n‖
          = ‖(q:ℂ)‖^(n*n+n) * ‖e1361F (q:ℂ) 0 z‖ / ‖qPoch (z*(q:ℂ)) (q:ℂ) n‖ := by
        rw [norm_div, norm_mul, norm_pow]
      rw [hnorm]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (hF0 z hz) (by positivity))
        (by positivity) hden
    have hqpow : ‖(q:ℂ)‖^(n*n+n) ≤ (1/4:ℝ)^(n*n+n) :=
      pow_le_pow_left₀ (norm_nonneg _) hQ1.le _
    have hratio : (8/5:ℝ)^n ≤ (4/3:ℝ)^n * (6/5)^(n+1) := by
      rw [show (6/5:ℝ)^(n+1) = (6/5)^n * (6/5) by rw [pow_succ]]
      rw [← mul_assoc, ← mul_pow, show (4/3:ℝ) * (6/5) = 8/5 by norm_num]
      calc (8/5:ℝ)^n = (8/5)^n * 1 := by rw [mul_one]
        _ ≤ (8/5)^n * (6/5) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have hgnorm : ‖e1361gfun q (n:ℤ) z‖
        = ‖e1361w (q:ℂ) z‖^n * ‖e1361F (q:ℂ) (n:ℤ) z‖ := by
      unfold e1361gfun
      rw [norm_mul, norm_mul]
      simp [norm_pow]
    rw [hgnorm]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwb n) hFbound
      (by positivity) (by positivity)).trans ?_
    calc (3/2:ℝ)^n * (‖(q:ℂ)‖^(n*n+n) * (3/2) / (15/16)^n)
        = (3/2) * ((8/5)^n * ‖(q:ℂ)‖^(n*n+n)) := by
          have h85 : (8/5:ℝ)^n = (3/2)^n / (15/16)^n := by
            rw [← div_pow]; norm_num
          rw [h85]
          ring
      _ ≤ (3/2) * ((8/5)^n * (1/4)^(n*n+n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hqpow (by positivity)) (by norm_num)
      _ ≤ (3/2) * ((4/3)^n * (6/5)^(n+1) * (1/4)^(n*n+n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hratio (by positivity)) (by norm_num)
      _ = (3/2) * e1361alpha n := by
          unfold e1361alpha
          ring
  have hneg : ∀ m : ℕ, ∀ z ∈ Metric.ball (0:ℂ) (1/4),
      ‖e1361gfun q (-((m+1:ℕ):ℤ)) z‖ ≤ (3/2) * (25/12) * (25/72)^m := by
    intro m z hz
    have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hwb : (3/5:ℝ) ≤ ‖e1361w (q:ℂ) z‖ := (e1361w_bounds q hq0 hq1 z hz).1
    have hclosed := e1361F_closed_neg (q:ℂ) hq_norm z hz' (m+1)
    have hg : ‖e1361g (q:ℂ) z (m+1)‖ ≤ (5/4)^(m+1) * ((2/3)^m * (1/4)^(m*(m+1)/2)) :=
      e1361g_norm_bound (q:ℂ) hQ1 z hz m
    have hwzpow : ‖e1361w (q:ℂ) z‖ ^ (-((m+1:ℕ):ℤ)) ≤ (5/3:ℝ)^(m+1) := by
      have hbase : (3/5:ℝ)^(m+1) ≤ ‖e1361w (q:ℂ) z‖^(m+1) :=
        pow_le_pow_left₀ (by norm_num) hwb (m+1)
      calc ‖e1361w (q:ℂ) z‖ ^ (-((m+1:ℕ):ℤ))
          = (‖e1361w (q:ℂ) z‖^(m+1))⁻¹ := by rw [zpow_neg, zpow_natCast]
        _ ≤ ((3/5:ℝ)^(m+1))⁻¹ :=
          inv_anti₀ (by positivity : (0:ℝ) < (3/5)^(m+1)) hbase
        _ = (5/3:ℝ)^(m+1) := by rw [← inv_pow]; norm_num
    have hgnorm : ‖e1361gfun q (-((m+1:ℕ):ℤ)) z‖
        = ‖e1361w (q:ℂ) z‖ ^ (-((m+1:ℕ):ℤ)) * ‖e1361F (q:ℂ) (-((m+1:ℕ):ℤ)) z‖ := by
      unfold e1361gfun
      rw [norm_mul, norm_mul]
      simp
    rw [hgnorm, hclosed, norm_mul]
    have hmain : ‖e1361w (q:ℂ) z‖ ^ (-((m+1:ℕ):ℤ)) *
        (‖e1361g (q:ℂ) z (m+1)‖ * ‖e1361F (q:ℂ) 0 z‖)
        ≤ (5/3)^(m+1) * (((5/4)^(m+1) * ((2/3)^m * (1/4)^(m*(m+1)/2))) * (3/2)) :=
      mul_le_mul hwzpow (mul_le_mul hg (hF0 z hz) (by positivity) (by positivity))
        (by positivity) (by positivity)
    refine hmain.trans ?_
    have h1 : (5/3:ℝ)^(m+1) * (5/4)^(m+1) * (2/3)^m = (25/12) * (25/18)^m := by
      have hprod : (5/3:ℝ)^m * (5/4)^m * (2/3)^m = (25/18)^m := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (5/3:ℝ)^(m+1) * (5/4)^(m+1) * (2/3)^m
          = (5/3) * (5/4) * ((5/3)^m * (5/4)^m * (2/3)^m) := by
            rw [show (5/3:ℝ)^(m+1) = (5/3) * (5/3)^m by rw [pow_succ']]
            rw [show (5/4:ℝ)^(m+1) = (5/4) * (5/4)^m by rw [pow_succ']]
            ring
        _ = (25/12) * (25/18)^m := by rw [hprod]; norm_num
    have h2 : (1/4:ℝ)^(m*(m+1)/2) ≤ (1/4)^m := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      rcases m with _ | _ | k
      · omega
      · omega
      · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        nlinarith
    calc (5/3:ℝ)^(m+1) * (((5/4)^(m+1) * ((2/3)^m * (1/4)^(m*(m+1)/2))) * (3/2))
        = (3/2) * ((25/12) * ((25/18)^m * (1/4)^(m*(m+1)/2))) := by
          have reassoc : (5/3:ℝ)^(m+1) *
              (((5/4)^(m+1) * ((2/3)^m * (1/4)^(m*(m+1)/2))) * (3/2))
              = ((5/3)^(m+1) * (5/4)^(m+1) * (2/3)^m) * ((1/4)^(m*(m+1)/2) * (3/2)) := by
            ring
          rw [reassoc, h1]
          ring
      _ ≤ (3/2) * ((25/12) * ((25/18)^m * (1/4)^m)) := by
          apply mul_le_mul_of_nonneg_left
          · apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_left h2 (by positivity)
            · positivity
          · positivity
      _ = (3/2) * (25/12) * (25/72)^m := by
          rw [show (25/72:ℝ) = 25/18 * (1/4) by norm_num, mul_pow]
          ring
  -- (3) the majorant is summable, and dominates the summands.
  have hsum : Summable (e1361majorant (3/2)) := by
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · have h : (fun n : ℕ => e1361majorant (3/2) (n:ℤ))
          = fun n => (3/2) * e1361alpha n := by
        funext n; exact e1361majorant_nat (3/2) n
      rw [h]
      exact summable_e1361alpha.mul_left (3/2)
    · have h : (fun n : ℕ => e1361majorant (3/2) (-(↑n + 1)))
          = fun n => (3/2) * (25/12) * (25/72)^n := by
        funext n
        rw [show -(↑n + 1 : ℤ) = -((n+1:ℕ):ℤ) by push_cast; ring]
        exact e1361majorant_neg (3/2) n
      rw [h]
      exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 25/72)
        (by norm_num : (25/72:ℝ) < 1)).mul_left ((3/2) * (25/12))
  have hbound : ∀ n z, z ∈ Metric.ball (0:ℂ) (1/4) →
      ‖e1361gfun q n z‖ ≤ e1361majorant (3/2) n := by
    intro n z hz
    by_cases hn : 0 ≤ n
    · have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
      rw [← hn', e1361majorant_nat]
      exact hpos n.toNat z hz
    · have hnlt : n < 0 := lt_of_not_ge hn
      have hidx : n = -((((-n-1).toNat) + 1 : ℕ) : ℤ) := by
        have h1 : (0:ℤ) ≤ -n - 1 := by omega
        have h2 : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg h1
        omega
      rw [hidx, e1361majorant_neg]
      exact hneg ((-n-1).toNat) z hz
  -- (4) uniform convergence of the partial sums on the disc.
  have hunif : TendstoUniformlyOn
      (fun t : Finset ℤ => fun z => ∑ n ∈ t, e1361gfun q n z) (e1361G q) atTop
      (Metric.ball (0:ℂ) (1/4)) := by
    change TendstoUniformlyOn (fun t : Finset ℤ => fun z => ∑ n ∈ t, e1361gfun q n z)
      (fun z => ∑' n : ℤ, e1361gfun q n z) atTop (Metric.ball (0:ℂ) (1/4))
    exact tendstoUniformlyOn_tsum hsum hbound
  -- (5) every summand is holomorphic on the disc, hence so are the partial sums and
  --     their iterated derivatives.
  have hgdiff : ∀ n : ℤ, DifferentiableOn ℂ (e1361gfun q n) (Metric.ball (0:ℂ) (1/4)) := by
    intro n
    have hw_ne : ∀ z ∈ Metric.ball (0:ℂ) (1/4), e1361w (q:ℂ) z ≠ 0 :=
      fun z hz => e1361w_ne q hq0 hq1 z hz
    have hw_diff : DifferentiableOn ℂ (e1361w (q:ℂ)) (Metric.ball (0:ℂ) (1/4)) :=
      e1361w_diff q hq0 hq1
    have h1 : DifferentiableOn ℂ (fun z : ℂ => (-1:ℂ)^n * e1361w (q:ℂ) z ^ n)
        (Metric.ball (0:ℂ) (1/4)) :=
      (hw_diff.zpow (Or.inl hw_ne)).const_mul ((-1:ℂ)^n)
    have h2 : DifferentiableOn ℂ (e1361F (q:ℂ) n) (Metric.ball (0:ℂ) (1/4)) :=
      (e1361F_differentiable (q:ℂ) hq_norm n).differentiableOn
    rw [show e1361gfun q n
        = (fun z : ℂ => (-1:ℂ)^n * e1361w (q:ℂ) z ^ n) * e1361F (q:ℂ) n from rfl]
    exact h1.mul h2
  have hPdiff : ∀ t : Finset ℤ,
      DifferentiableOn ℂ (fun z => ∑ n ∈ t, e1361gfun q n z) (Metric.ball (0:ℂ) (1/4)) := by
    intro t
    have h := DifferentiableOn.sum (u := t) (A := e1361gfun q) (fun n hn => hgdiff n)
    rw [Finset.sum_fn] at h
    exact h
  have hFdiff : ∀ k : ℕ, ∀ t : Finset ℤ,
      DifferentiableOn ℂ (iteratedDeriv k (fun z => ∑ n ∈ t, e1361gfun q n z))
        (Metric.ball (0:ℂ) (1/4)) := by
    intro k
    induction k with
    | zero =>
        intro t
        simpa [iteratedDeriv_zero] using hPdiff t
    | succ k ih =>
        intro t
        rw [iteratedDeriv_succ]
        exact (ih t).deriv Metric.isOpen_ball
  -- (6) locally uniform convergence of the iterated derivatives.
  have hloc : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun t : Finset ℤ => iteratedDeriv k (fun z => ∑ n ∈ t, e1361gfun q n z))
      (iteratedDeriv k (e1361G q)) atTop (Metric.ball (0:ℂ) (1/4)) := by
    intro k
    induction k with
    | zero =>
        simpa [iteratedDeriv_zero] using hunif.tendstoLocallyUniformlyOn
    | succ k ih =>
        have hderiv := ih.deriv (Filter.Eventually.of_forall (fun t => hFdiff k t)) Metric.isOpen_ball
        have hs : (fun t : Finset ℤ => iteratedDeriv (k+1) (fun z => ∑ n ∈ t, e1361gfun q n z))
            = deriv ∘ (fun t : Finset ℤ => iteratedDeriv k (fun z => ∑ n ∈ t, e1361gfun q n z)) := by
          funext t; exact iteratedDeriv_succ
        rw [hs, iteratedDeriv_succ]
        exact hderiv
  -- (7) evaluate at `0` and identify the partial sums of the Taylor coefficients.
  have hfinal : Tendsto
      (fun t : Finset ℤ => ∑ n ∈ t, iteratedDeriv N (e1361gfun q n) 0)
      atTop (𝓝 (iteratedDeriv N (e1361G q) 0)) := by
    have h0mem : (0:ℂ) ∈ Metric.ball (0:ℂ) (1/4) := Metric.mem_ball_self (by norm_num)
    have h0nhds : Metric.ball (0:ℂ) (1/4) ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ (by norm_num)
    have hT := (hloc N).tendsto_at h0mem
    refine hT.congr (fun t => ?_)
    rw [iteratedDeriv_fun_sum]
    intro n hn
    have hw_ne : ∀ z ∈ Metric.ball (0:ℂ) (1/4), e1361w (q:ℂ) z ≠ 0 :=
      fun z hz => e1361w_ne q hq0 hq1 z hz
    have hw_diff : DifferentiableOn ℂ (e1361w (q:ℂ)) (Metric.ball 0 (1/4)) :=
      e1361w_diff q hq0 hq1
    have hw_pow_diff : DifferentiableOn ℂ (fun z : ℂ => e1361w (q:ℂ) z ^ n)
        (Metric.ball 0 (1/4)) :=
      hw_diff.zpow (Or.inl hw_ne)
    have hw_pow_cd : ContDiffAt ℂ N (fun z : ℂ => e1361w (q:ℂ) z ^ n) 0 :=
      (hw_pow_diff.contDiffOn Metric.isOpen_ball).contDiffAt h0nhds
    have hf_cd : ContDiffAt ℂ N (fun z : ℂ => (-1:ℂ)^n * e1361w (q:ℂ) z ^ n) 0 :=
      contDiffAt_const.mul hw_pow_cd
    have hF_cd : ContDiffAt ℂ N (e1361F (q:ℂ) n) 0 :=
      (e1361F_differentiable (q:ℂ) hq_norm n).contDiff.contDiffAt
    rw [show e1361gfun q n
        = (fun z : ℂ => (-1:ℂ)^n * e1361w (q:ℂ) z ^ n) * e1361F (q:ℂ) n from rfl]
    exact hf_cd.mul hF_cd
  exact hfinal

/-- D9a: `G = 0` on the disc. -/
lemma e1361G_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    e1361G q z = 0 := by
  have hqn : ‖(q:ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqn]; linarith
  have hQ1 : ‖(q:ℂ)‖ < 1/4 := by rw [hqn]; exact hq1
  have hz' : ‖z‖ < 1/4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hu := e1361uLim_mem q hq0 hq1 z hz
  have h1 := e1361w_summable_pos (q:ℂ) hQ hQ1 z hz (e1361uLim (q:ℂ) z) hu
  have h2 := e1361w_summable_neg (q:ℂ) hQ hQ1 z hz (e1361uLim (q:ℂ) z) hu
  have hS := e1361Phi_eq (q:ℂ) z (e1361w (q:ℂ) z) hQ hz'
    (e1361w_ne q hq0 hq1 z hz) h1 h2
  rw [e1361H_w_zero q hq0 hq1 z hz, mul_zero] at hS
  unfold e1361G e1361gfun
  exact hS.tsum_eq

/-- D9b: all Taylor coefficients of `G` vanish. -/
lemma e1361G_iteratedDeriv_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) :
    iteratedDeriv N (e1361G q) 0 = 0 := by
  have heq : e1361G q =ᶠ[𝓝 (0:ℂ)] (fun _ => (0:ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4)] with z hz
    exact e1361G_zero q hq0 hq1 z hz
  rw [Filter.EventuallyEq.iteratedDeriv_eq N heq, iteratedDeriv_const]
  split_ifs <;> rfl

/-- D10: `yw = ch13Y`. -/
lemma e1361yw_eq_ch13Y (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    e1361yw q = ch13Y (q:ℂ) := by
  have hq : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]; linarith
  refine (theorem_13_5_1_unique (q:ℂ) hq).2 (e1361yw q) (by simp [e1361yw]) (fun N => ?_)
  rw [← formalCoeff_eq_rec (q:ℂ) (e1361yw q) N hq]
  unfold ch13FormalCoeff
  have hS := (e1361sum_taylor q hq0 hq1 N).div_const (Nat.factorial N : ℂ)
  rw [e1361G_iteratedDeriv_zero q hq0 hq1 N, zero_div] at hS
  rw [tsum_congr (fun n => (e1361term_taylor q hq0 hq1 N n).symm)]
  exact hS.tsum_eq

/-- E1: `1 - w(z) = Σ_{i≥1} ch13Y(i) z^i` for `z` in the disc. -/
lemma e1361Y_hasSum (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) (1/4)) :
    HasSum (fun i : ℕ => ch13Y (q:ℂ) (i+1) * z^(i+1)) (1 - e1361w (q:ℂ) z) := by
  have hT := Complex.hasSum_taylorSeries_on_ball (e1361w_diff q hq0 hq1) hz
  have hT1 : HasSum (fun i : ℕ => (((i+1).factorial : ℂ))⁻¹ • (z - 0)^(i+1) •
      iteratedDeriv (i+1) (e1361w (q:ℂ)) 0) (e1361w (q:ℂ) z - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hT
    simpa [e1361w_zero q hq0 hq1] using h
  have hneg := hT1.neg
  rw [neg_sub] at hneg
  refine hneg.congr_fun (fun i => ?_)
  have hy := congrFun (e1361yw_eq_ch13Y q hq0 hq1) (i+1)
  rw [e1361yw, if_neg (Nat.succ_ne_zero i)] at hy
  rw [← hy, smul_eq_mul, smul_eq_mul, sub_zero]
  ring

lemma e1361_qpow_mem (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) (hN : 0 < N) :
    (q:ℂ)^N ∈ Metric.ball (0:ℂ) (1/4) := by
  rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq0]
  calc q^N ≤ q^1 := pow_le_pow_of_le_one hq0.le (by linarith) (Nat.succ_le_of_lt hN)
    _ = q := pow_one q
    _ < 1/4 := hq1

/-- E2: summability of the `N`-th `ch13Omega` series and `ch13Omega N = w(q^N)`. -/
lemma e1361omega_eq_w (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) (hN : 0 < N) :
    Summable (fun i : ℕ => ch13Y (q:ℂ) (i+1) * (q:ℂ)^(N*(i+1))) ∧
    ch13Omega (q:ℂ) N = e1361w (q:ℂ) ((q:ℂ)^N) := by
  have hS := e1361Y_hasSum q hq0 hq1 _ (e1361_qpow_mem q hq0 hq1 N hN)
  simp only [← pow_mul] at hS
  refine ⟨hS.summable, ?_⟩
  unfold ch13Omega
  rw [hS.tsum_eq]
  ring

/-- E3: `w(q^N) = -q^{2N} · ch13KInfRoot q N`. -/
lemma e1361w_eq_root (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) (hN : 0 < N) :
    e1361w (q:ℂ) ((q:ℂ)^N) = -((q:ℂ)^(2*N)) * (ch13KInfRoot q N : ℂ) := by
  have hqn : ‖(q:ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have hQ : ‖(q:ℂ)‖ < 1 := by rw [hqn]; linarith
  have hQ0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hz : (q:ℂ)^N ∈ Metric.ball (0:ℂ) (1/4) := e1361_qpow_mem q hq0 hq1 N hN
  have hw : e1361w (q:ℂ) ((q:ℂ)^N) ≠ 0 := e1361w_ne q hq0 hq1 _ hz
  have hH0 := e1361H_w_zero q hq0 hq1 ((q:ℂ)^N) hz
  have hHk := e1361H_kinf (q:ℂ) hQ hQ0 N hN (e1361w (q:ℂ) ((q:ℂ)^N)) hw
  rw [hHk] at hH0
  have hPne : qPoch (q:ℂ) (q:ℂ) N * (-1:ℂ)^N * (q:ℂ)^(N*N-N) /
      (e1361w (q:ℂ) ((q:ℂ)^N))^N ≠ 0 := by
    refine div_ne_zero ?_ ?_
    · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact qPoch_self_ne (q:ℂ) hQ N
      · exact pow_ne_zero _ (by norm_num)
      · exact pow_ne_zero _ hQ0
    · exact pow_ne_zero _ hw
  have hK : ch13KInf (q:ℂ) (-e1361w (q:ℂ) ((q:ℂ)^N) / (q:ℂ)^(2*N)) = 0 :=
    (mul_eq_zero.mp hH0).resolve_left hPne
  obtain ⟨M, hM, hx⟩ := kinf_zero_iff q hq0 hq1 _ hK
  set x : ℝ := ch13KInfRoot q M with hxdef
  have hxlo : -(q^(2*M))⁻¹ < x := (theorem_13_6_1_core q hq0 hq1 M hM).1
  have hxhi : x < -(q^(2*M-1))⁻¹ := (theorem_13_6_1_core q hq0 hq1 M hM).2.1
  have hxneg : x < 0 := by
    have hp : 0 < (q^(2*M-1))⁻¹ := inv_pos.mpr (pow_pos hq0 _)
    linarith
  have hw_eq : e1361w (q:ℂ) ((q:ℂ)^N) = -((q:ℂ)^(2*N)) * (x : ℂ) := by
    have hQ2 : (q:ℂ)^(2*N) ≠ 0 := pow_ne_zero _ hQ0
    rw [div_eq_iff hQ2] at hx
    linear_combination -hx
  have hw_abs : ‖e1361w (q:ℂ) ((q:ℂ)^N)‖ = -q^(2*N) * x := by
    rw [hw_eq]
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hxneg]
    ring
  have hwlo : (3/5:ℝ) ≤ -q^(2*N) * x := by
    rw [← hw_abs]; exact (e1361w_bounds q hq0 hq1 _ hz).1
  have hwhi : -q^(2*N) * x ≤ 3/2 := by
    rw [← hw_abs]; exact (e1361w_bounds q hq0 hq1 _ hz).2
  have hMN : M = N := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hltM | hgtM
    · have hexp : 2*M ≤ 2*N - 2 := by omega
      have hqle : q^(2*N-2) ≤ q^(2*M) :=
        pow_le_pow_of_le_one hq0.le (by linarith) hexp
      have hlt1 : -q^(2*N) * x < q^(2*N) / q^(2*M) := by
        have h := mul_lt_mul_of_neg_left hxlo (show -q^(2*N) < 0 by
          have : 0 < q^(2*N) := pow_pos hq0 _; linarith)
        calc -q^(2*N) * x < -q^(2*N) * (-(q^(2*M))⁻¹) := h
          _ = q^(2*N) / q^(2*M) := by rw [div_eq_mul_inv]; ring
      have hstep1 : q^(2*N) / q^(2*M) ≤ q^(2*N) / q^(2*N-2) :=
        div_le_div_of_nonneg_left (pow_pos hq0 _).le (pow_pos hq0 _) hqle
      have hstep2 : q^(2*N) / q^(2*N-2) = q^2 := by
        rw [div_eq_iff (pow_ne_zero _ hq0.ne'), ← pow_add]
        congr 1
        omega
      have hq2 : q^2 < 1/16 := by nlinarith
      have : -q^(2*N) * x < 1/16 := by
        calc -q^(2*N) * x < q^(2*N) / q^(2*M) := hlt1
          _ ≤ q^(2*N) / q^(2*N-2) := hstep1
          _ = q^2 := hstep2
          _ < 1/16 := hq2
      linarith
    · have hexp : 2*N + 1 ≤ 2*M - 1 := by omega
      have hqle : q^(2*M-1) ≤ q^(2*N+1) :=
        pow_le_pow_of_le_one hq0.le (by linarith) hexp
      have hgt1 : q^(2*N) / q^(2*M-1) < -q^(2*N) * x := by
        have h := mul_lt_mul_of_neg_left hxhi (show -q^(2*N) < 0 by
          have : 0 < q^(2*N) := pow_pos hq0 _; linarith)
        calc q^(2*N) / q^(2*M-1) = -q^(2*N) * (-(q^(2*M-1))⁻¹) := by
              rw [div_eq_mul_inv]; ring
          _ < -q^(2*N) * x := h
      have hstep1 : q^(2*N) / q^(2*N+1) ≤ q^(2*N) / q^(2*M-1) :=
        div_le_div_of_nonneg_left (pow_pos hq0 _).le (pow_pos hq0 _) hqle
      have hstep2 : q^(2*N) / q^(2*N+1) = 1/q := by
        rw [pow_succ]
        field_simp [pow_ne_zero _ hq0.ne']
      have hinv : (4:ℝ) < 1/q := by
        have := one_div_lt_one_div_of_lt hq0 hq1
        norm_num at this ⊢
        exact this
      have : (4:ℝ) < -q^(2*N) * x := by
        calc (4:ℝ) < 1/q := hinv
          _ = q^(2*N) / q^(2*N+1) := hstep2.symm
          _ ≤ q^(2*N) / q^(2*M-1) := hstep1
          _ < -q^(2*N) * x := hgt1
      linarith
  rw [hw_eq, hxdef, hMN]

/-- E4: `ch13Omega N ≠ 0` for `N ≥ 1`. -/
lemma e1361omega_ne_zero (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (N : ℕ) (hN : 0 < N) :
    ch13Omega (q:ℂ) N ≠ 0 := by
  rw [(e1361omega_eq_w q hq0 hq1 N hN).2]
  exact e1361w_ne q hq0 hq1 _ (e1361_qpow_mem q hq0 hq1 N hN)

end
end RamanujanLostNotebook.PartI


