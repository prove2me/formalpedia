-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_14_2_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T07:46:59.710411+00:00
-- url     : https://prove2.me/submissions/8264b09c-7b74-4175-a895-b495a1224d8f

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_14_2_2_b`

Title: Theta asymptotic with positive arguments.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.2, p. 311, eq. (14.2.7).
Follows from: Mathlib's two-variable Jacobi theta function and its functional equation
(`jacobiTheta₂_functional_equation`).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

/-- The exponent integers `k(k+1)/2` and `k(k-1)/2` are nonnegative and cast to the
corresponding real values. -/
lemma int_theta_exponents (k : ℤ) :
    (0 ≤ k * (k + 1) / 2) ∧ (0 ≤ k * (k - 1) / 2) ∧
      (((k * (k + 1) / 2).toNat : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2) ∧
      (((k * (k - 1) / 2).toNat : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2) := by
  have h1 : 0 ≤ k * (k + 1) := by
    rcases le_or_gt (0:ℤ) k with hk | hk
    · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h2 : 0 ≤ k * (k - 1) := by
    rcases le_or_gt (1:ℤ) k with hk | hk
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hd1 : 0 ≤ k * (k + 1) / 2 := Int.ediv_nonneg h1 (by norm_num)
  have hd2 : 0 ≤ k * (k - 1) / 2 := Int.ediv_nonneg h2 (by norm_num)
  have hc1 : (((k * (k + 1) / 2).toNat : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2) := by
    have hz : ((k * (k + 1) / 2).toNat : ℤ) = k * (k + 1) / 2 := Int.toNat_of_nonneg hd1
    have hz' := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at hz'
    rw [Int.cast_div (Int.even_mul_succ_self k).two_dvd (by norm_num : (2:ℝ) ≠ 0)] at hz'
    push_cast at hz'
    exact hz'
  have hc2 : (((k * (k - 1) / 2).toNat : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2) := by
    have hz : ((k * (k - 1) / 2).toNat : ℤ) = k * (k - 1) / 2 := Int.toNat_of_nonneg hd2
    have hz' := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at hz'
    rw [Int.cast_div (Int.even_mul_pred_self k).two_dvd (by norm_num : (2:ℝ) ≠ 0)] at hz'
    push_cast at hz'
    exact hz'
  exact ⟨hd1, hd2, hc1, hc2⟩

/-- The summand of `ramanujanTheta` equals the corresponding Jacobi theta summand. -/
lemma ramanujanTheta_summand (m n : ℝ) (hm : 0 < m) (hn : 0 < n) (q : ℝ) (hq0 : 0 < q)
    (k : ℤ) :
    ((Real.rpow q m : ℝ) : ℂ) ^ (k*(k+1)/2).toNat *
      ((Real.rpow q n : ℝ) : ℂ) ^ (k*(k-1)/2).toNat =
    jacobiTheta₂_term k
      (Complex.I * ((-Real.log q * ((m - n) / 2)) / (2 * Real.pi)))
      (Complex.I * ((-Real.log q * ((m + n) / 2)) / Real.pi)) := by
  rw [jacobiTheta₂_term]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hqm : ((Real.rpow q m : ℝ) : ℂ) = Complex.exp ((Real.log q * m : ℝ) : ℂ) := by
    rw [show Real.rpow q m = Real.exp (Real.log q * m) from Real.rpow_def_of_pos hq0 m,
      Complex.ofReal_exp]
  have hqn : ((Real.rpow q n : ℝ) : ℂ) = Complex.exp ((Real.log q * n : ℝ) : ℂ) := by
    rw [show Real.rpow q n = Real.exp (Real.log q * n) from Real.rpow_def_of_pos hq0 n,
      Complex.ofReal_exp]
  rw [hqm, hqn, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  obtain ⟨_, _, h1cast, h2cast⟩ := int_theta_exponents k
  have h1c : ((((k * (k + 1) / 2).toNat : ℕ) : ℂ)) =
      (((k : ℝ) * ((k : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, h1cast]
  have h2c : ((((k * (k - 1) / 2).toNat : ℕ) : ℂ)) =
      (((k : ℝ) * ((k : ℝ) - 1) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, h2cast]
  rw [h1c, h2c]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  field_simp [hpi_ne]

/-- `ramanujanTheta` is the two-variable Jacobi theta function. -/
lemma ramanujanTheta_eq_jacobiTheta₂ (m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (q : ℝ) (hq0 : 0 < q) :
    ramanujanTheta ((Real.rpow q m : ℂ)) ((Real.rpow q n : ℂ)) =
      jacobiTheta₂
        (Complex.I * ((-Real.log q * ((m - n) / 2)) / (2 * Real.pi)))
        (Complex.I * ((-Real.log q * ((m + n) / 2)) / Real.pi)) := by
  rw [ramanujanTheta, jacobiTheta₂]
  exact tsum_congr (fun k => ramanujanTheta_summand m n hm hn q hq0 k)

/-- The functional equation, after substituting the arguments, gives the quotient in the
goal as a product of a Gaussian factor and a theta value with real argument. -/
lemma ramanujanTheta_quotient (m n : ℝ) (hm : 0 < m) (hn : 0 < n) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ramanujanTheta ((Real.rpow q m : ℂ)) ((Real.rpow q n : ℂ)) /
      ((Real.sqrt (2 * Real.pi / ((m + n) * |Real.log q|))) : ℂ) =
    Complex.exp (((-Real.log q) * ((m - n) / 2)^2 / (4 * ((m+n)/2)) : ℝ) : ℂ) *
      jacobiTheta₂ (((m - n) / 2 / (2 * ((m+n)/2)) : ℝ) : ℂ)
        (Complex.I * ((Real.pi / ((-Real.log q) * ((m+n)/2)) : ℝ) : ℂ)) := by
  set t : ℝ := -Real.log q with htdef
  set A : ℝ := (m + n) / 2 with hAdef
  set B : ℝ := (m - n) / 2 with hBdef
  have ht_pos : 0 < t := by
    rw [htdef]
    have := Real.log_neg hq0 hq1
    linarith
  have hA_pos : 0 < A := by rw [hAdef]; linarith
  have hlog : Real.log q = -t := by rw [htdef]; ring
  have habslog : |Real.log q| = t := by rw [hlog, abs_neg, abs_of_pos ht_pos]
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht_ne
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA_ne
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hθ := ramanujanTheta_eq_jacobiTheta₂ m n hm hn q hq0
  have htcast : ((t:ℝ):ℂ) = -↑(Real.log q) := by rw [htdef]; push_cast; ring
  have hAcast : ((m:ℂ) + (n:ℂ))/2 = ↑A := by rw [hAdef]; push_cast; ring
  have hBcast : ((m:ℂ) - (n:ℂ))/2 = ↑B := by rw [hBdef]; push_cast; ring
  rw [← htcast, hAcast, hBcast] at hθ
  set z : ℂ := Complex.I * (((t:ℂ) * B)/(2*Real.pi)) with hzdef
  set τ : ℂ := Complex.I * (((t:ℂ) * A)/Real.pi) with hτdef
  have hfe := jacobiTheta₂_functional_equation z τ
  have h1 : -Complex.I * τ = ((t*A/Real.pi : ℝ) : ℂ) := by
    rw [hτdef]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : (-Complex.I * τ) ^ (1/2:ℂ) = ((Real.sqrt (t*A/Real.pi) : ℝ) : ℂ) := by
    have hx : 0 ≤ t*A/Real.pi := by positivity
    rw [h1, show ((1/2:ℂ)) = ((1/2:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_cpow hx (1/2), ← Real.sqrt_eq_rpow]
  have hz2 : z^2 = -((((t*B/(2*Real.pi)) : ℝ) : ℂ)^2) := by
    rw [hzdef]
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have h3 : -Real.pi * Complex.I * z^2 / τ = ((t*B^2/(4*A) : ℝ) : ℂ) := by
    rw [hz2, hτdef]
    push_cast
    field_simp
    ring
  have h4 : z / τ = ((B/(2*A) : ℝ) : ℂ) := by
    rw [hzdef, hτdef]
    push_cast
    field_simp [htC, hAC]
  have h5 : -1/τ = Complex.I * ((Real.pi/(t*A) : ℝ) : ℂ) := by
    rw [hτdef]
    push_cast
    field_simp [htC, hAC]
    rw [Complex.I_sq]
  rw [h2, h3, h4, h5] at hfe
  have hsqrt_real : Real.sqrt (2*Real.pi/((m+n)*t)) = (Real.sqrt (t*A/Real.pi))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
    rw [hAdef]
    ring
  have hS2 : ((Real.sqrt (2*Real.pi/((m+n)*|Real.log q|)) : ℝ) : ℂ) =
      ((Real.sqrt (t*A/Real.pi) : ℝ) : ℂ)⁻¹ := by
    rw [habslog, hsqrt_real]
    simp
  have hS1ne : ((Real.sqrt (t*A/Real.pi) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [hθ, hfe, hS2]
  field_simp [hS1ne]

/-- The theta function at real argument and large imaginary part tends to one. -/
lemma tendsto_jacobiTheta₂_real (x : ℝ) :
    Filter.Tendsto (fun Y : ℝ => jacobiTheta₂ (x:ℂ) (Complex.I * (Y:ℂ)))
      Filter.atTop (nhds 1) := by
  have hb_tendsto : Filter.Tendsto
      (fun Y : ℝ => 2 / (1 - Real.exp (-Real.pi * Y)) * Real.exp (-Real.pi * Y))
      Filter.atTop (nhds 0) := by
    have harg : Filter.Tendsto (fun Y : ℝ => Real.pi * Y) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity : (0:ℝ) < Real.pi) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun Y : ℝ => Real.exp (-Real.pi * Y))
        Filter.atTop (nhds 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
      simpa [Function.comp_def, neg_mul] using this
    have hden : Filter.Tendsto (fun Y : ℝ => 1 - Real.exp (-Real.pi * Y))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hexp
    have hdiv : Filter.Tendsto (fun Y : ℝ => 2 / (1 - Real.exp (-Real.pi * Y)))
        Filter.atTop (nhds 2) := by
      have h2 : Filter.Tendsto (fun _ : ℝ => (2:ℝ)) Filter.atTop (nhds 2) :=
        tendsto_const_nhds
      have h := h2.div hden (by norm_num : (1:ℝ) ≠ 0)
      have heq : ((fun _ : ℝ => (2:ℝ)) / fun Y : ℝ => 1 - Real.exp (-Real.pi * Y)) =
          fun Y : ℝ => 2 / (1 - Real.exp (-Real.pi * Y)) := by
        ext Y; rfl
      rw [heq] at h
      simpa using h
    have h := hdiv.mul hexp
    simpa using h
  have hbound : ∀ᶠ Y : ℝ in Filter.atTop,
      ‖jacobiTheta₂ (x:ℂ) (Complex.I * (Y:ℂ)) - 1‖ ≤
        2 / (1 - Real.exp (-Real.pi * Y)) * Real.exp (-Real.pi * Y) := by
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with Y hY
    have hτ : 0 < (Complex.I * (Y:ℂ)).im := by
      have : (Complex.I * (Y:ℂ)).im = Y := by simp
      rw [this]
      linarith
    have hs : Summable (fun n : ℤ => jacobiTheta₂_term n (x:ℂ) (Complex.I*(Y:ℂ))) :=
      (hasSum_jacobiTheta₂_term (x:ℂ) hτ).summable
    have hsplit := hs.tsum_eq_add_tsum_ite (0:ℤ)
    have hterm0 : jacobiTheta₂_term 0 (x:ℂ) (Complex.I*(Y:ℂ)) = 1 := by
      simp [jacobiTheta₂_term]
    have hsub : jacobiTheta₂ (x:ℂ) (Complex.I*(Y:ℂ)) - 1 =
        ∑' n : ℤ, ite (n = 0) 0 (jacobiTheta₂_term n (x:ℂ) (Complex.I*(Y:ℂ))) := by
      rw [jacobiTheta₂, hsplit, hterm0]
      ring
    have hs_ite : Summable (fun n : ℤ =>
        ite (n = 0) 0 (jacobiTheta₂_term n (x:ℂ) (Complex.I*(Y:ℂ)))) := by
      refine Summable.of_norm_bounded hs.norm ?_
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    have hnorm_eq : (∑' n : ℤ,
        ‖ite (n = 0) 0 (jacobiTheta₂_term n (x:ℂ) (Complex.I*(Y:ℂ)))‖) =
        ∑' n : ℤ, ite (n = 0) 0 (Real.exp (-Real.pi * (n:ℝ)^2 * Y)) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, if_false]
        rw [norm_jacobiTheta₂_term]
        simp
    have hT : (∑' n : ℤ, ite (n = 0) 0 (Real.exp (-Real.pi * (n:ℝ)^2 * Y))) =
        (jacobiTheta (Complex.I * (Y:ℂ)) - 1).re := by
      have hS : Summable (fun n : ℤ => Real.exp (-Real.pi * (n:ℝ)^2 * Y)) := by
        have hs0 : Summable (fun n : ℤ => jacobiTheta₂_term n 0 (Complex.I*(Y:ℂ))) :=
          (hasSum_jacobiTheta₂_term 0 hτ).summable
        refine Summable.of_norm_bounded hs0.norm ?_
        intro n
        rw [norm_jacobiTheta₂_term]
        simp
      have hsplitR := hS.tsum_eq_add_tsum_ite (0:ℤ)
      have hsumR : (∑' n : ℤ,
          ite (n = 0) 0 (Real.exp (-Real.pi * (n:ℝ)^2 * Y))) =
          (∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2 * Y)) - 1 := by
        rw [hsplitR]
        simp
      have hJ : jacobiTheta (Complex.I*(Y:ℂ)) =
          ((∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2 * Y) : ℝ) : ℂ) := by
        have hcongr : (∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (n:ℂ)^2 * (Complex.I*(Y:ℂ)))) =
            ∑' n : ℤ, ((Real.exp (-Real.pi * (n:ℝ)^2 * Y) : ℝ) : ℂ) := by
          apply tsum_congr
          intro n
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [jacobiTheta, hcongr, ← Complex.ofReal_tsum]
      rw [hJ]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      exact hsumR
    calc
      ‖jacobiTheta₂ (x:ℂ) (Complex.I*(Y:ℂ)) - 1‖
          = ‖∑' n : ℤ, ite (n = 0) 0
              (jacobiTheta₂_term n (x:ℂ) (Complex.I*(Y:ℂ)))‖ := by rw [hsub]
      _ ≤ ∑' n : ℤ, ‖ite (n = 0) 0
              (jacobiTheta₂_term n (x:ℂ) (Complex.I*(Y:ℂ)))‖ :=
            norm_tsum_le_tsum_norm hs_ite.norm
      _ = ∑' n : ℤ, ite (n = 0) 0 (Real.exp (-Real.pi * (n:ℝ)^2 * Y)) := hnorm_eq
      _ = (jacobiTheta (Complex.I*(Y:ℂ)) - 1).re := hT
      _ ≤ ‖jacobiTheta (Complex.I*(Y:ℂ)) - 1‖ := Complex.re_le_norm _
      _ ≤ 2 / (1 - Real.exp (-Real.pi * Y)) * Real.exp (-Real.pi * Y) := by
            simpa using norm_jacobiTheta_sub_one_le hτ
  have h0 : Filter.Tendsto
      (fun Y : ℝ => jacobiTheta₂ (x:ℂ) (Complex.I * (Y:ℂ)) - 1) Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound hb_tendsto
  have h1 : Filter.Tendsto
      (fun Y : ℝ => (jacobiTheta₂ (x:ℂ) (Complex.I * (Y:ℂ)) - 1) + 1)
      Filter.atTop (nhds (0 + 1)) :=
    h0.add (tendsto_const_nhds (x := (1:ℂ)))
  simpa [sub_add_cancel] using h1

/-- The change of variable `q ↦ -log q` tends to `0⁺`. -/
lemma tendsto_neg_log_one : Filter.Tendsto (fun q : ℝ => -Real.log q)
    (nhdsWithin 1 (Set.Ioo 0 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hlog : Filter.Tendsto (fun q : ℝ => Real.log q)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have h := hcont.tendsto
    rw [Real.log_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hneg : Filter.Tendsto (fun q : ℝ => -Real.log q)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
    simpa using hlog.neg
  have hev : ∀ᶠ q in nhdsWithin 1 (Set.Ioo 0 1), -Real.log q ∈ Set.Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact neg_pos.mpr (Real.log_neg hq.1 hq.2)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg hev

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Filter.Tendsto (fun q : ℝ =>
      ramanujanTheta ((Real.rpow q m : ℂ)) ((Real.rpow q n : ℂ)) /
        ((Real.sqrt (2 * Real.pi / ((m + n) * |Real.log q|))) : ℂ))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by
  set A : ℝ := (m + n) / 2 with hAdef
  set B : ℝ := (m - n) / 2 with hBdef
  have hA_pos : 0 < A := by rw [hAdef]; linarith
  have h6 := tendsto_neg_log_one
  have h6' : Filter.Tendsto (fun q : ℝ => -Real.log q)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) :=
    h6.mono_right nhdsWithin_le_nhds
  have hY : Filter.Tendsto (fun q : ℝ => Real.pi / ((-Real.log q) * A))
      (nhdsWithin 1 (Set.Ioo 0 1)) Filter.atTop := by
    have hinv : Filter.Tendsto (fun q : ℝ => 1 / (-Real.log q))
        (nhdsWithin 1 (Set.Ioo 0 1)) Filter.atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp h6
    have hconst : Filter.Tendsto (fun _ : ℝ => Real.pi / A)
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (Real.pi / A)) := tendsto_const_nhds
    have hmul : Filter.Tendsto (fun q : ℝ => (Real.pi / A) * (1 / (-Real.log q)))
        (nhdsWithin 1 (Set.Ioo 0 1)) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity : (0:ℝ) < Real.pi / A) hinv
    have heq : (fun q : ℝ => Real.pi / ((-Real.log q) * A)) =
        fun q : ℝ => (Real.pi / A) * (1 / (-Real.log q)) := by
      ext q
      field_simp
    rw [heq]
    exact hmul
  have htheta : Filter.Tendsto
      (fun q : ℝ => jacobiTheta₂ (B/(2*A))
        (Complex.I * ((Real.pi / ((-Real.log q) * A)) : ℂ)))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by
    simpa [Function.comp_def] using (tendsto_jacobiTheta₂_real (B/(2*A))).comp hY
  have hexp : Filter.Tendsto
      (fun q : ℝ => Complex.exp ((-Real.log q) * B^2 / (4*A) : ℝ))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by
    have harg : Filter.Tendsto (fun q : ℝ => (-Real.log q) * B^2 / (4*A))
        (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 0) := by
      have hconst : Filter.Tendsto (fun _ : ℝ => B^2/(4*A))
          (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (B^2/(4*A))) := tendsto_const_nhds
      have h := h6'.mul hconst
      have hlim : (0:ℝ) * (B^2/(4*A)) = 0 := by ring
      rw [hlim] at h
      refine h.congr' ?_
      filter_upwards with q
      ring
    have hcont : ContinuousAt (fun x : ℝ => Complex.exp (x:ℂ)) 0 := by fun_prop
    have h := hcont.tendsto.comp harg
    have heq : ((fun x : ℝ => Complex.exp (x:ℂ)) ∘
        fun q : ℝ => (-Real.log q) * B^2 / (4*A)) =
        fun q : ℝ => Complex.exp ((-Real.log q) * B^2 / (4*A) : ℝ) := by
      ext q; rfl
    rw [heq] at h
    simpa using h
  have hprod : Filter.Tendsto
      (fun q : ℝ => Complex.exp ((-Real.log q) * B^2 / (4*A) : ℝ) *
        jacobiTheta₂ (B/(2*A)) (Complex.I * ((Real.pi / ((-Real.log q) * A)) : ℂ)))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by
    simpa using hexp.mul htheta
  apply Filter.Tendsto.congr' _ hprod
  filter_upwards [self_mem_nhdsWithin] with q hq
  have := ramanujanTheta_quotient m n hm hn q hq.1 hq.2
  simpa [hAdef, hBdef] using this.symm

