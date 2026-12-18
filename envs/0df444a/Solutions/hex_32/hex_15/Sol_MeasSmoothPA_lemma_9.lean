-- Prove2me | solution 1 for MeasSmoothPA.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:42:35.470673+00:00
-- url     : https://prove2.me/submissions/b091f657-b68d-4214-813c-9f91de39d5f6

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

namespace L9

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem trace_eq_sum_col {ι : Type*} [Fintype ι] [DecidableEq ι] (U M : Matrix ι ι ℂ) (hU : star U * U = 1)
    (hU' : U * star U = 1) :
    M.trace = ∑ i, star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Pi.star_apply,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem trace_psd_mul_nonneg (Y P : Matrix d d ℂ) (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  set hPh := hP.1
  set U := (hPh.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (Y * P) hUU hUU', Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hc : (fun k => U k i) = ⇑(hPh.eigenvectorBasis i) := by funext k; simp [U]
  rw [← Matrix.mulVec_mulVec, hc, hPh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, dotProduct_smul]
  rw [← hc]
  have h1 := hY.dotProduct_mulVec_nonneg (fun k => U k i)
  have h2 := hP.eigenvalues_nonneg i
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg h2 (Complex.nonneg_iff.mp h1).1

theorem coord_le_cPlusNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ cPlusNorm v := by
  unfold cPlusNorm
  have hsplit : ∑ x, |v x| = |v i| + ∑ x ∈ Finset.univ.erase i, |v x| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsplit2 : ∑ x, v x = v i + ∑ x ∈ Finset.univ.erase i, v x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h3 : |∑ x ∈ Finset.univ.erase i, v x| ≤ ∑ x ∈ Finset.univ.erase i, |v x| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [hsplit, hsplit2]
  have h4 : |v i| ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := by
    have := abs_sub_le (v i + ∑ x ∈ Finset.univ.erase i, v x) 0 (∑ x ∈ Finset.univ.erase i, v x)
    have e : v i = (v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x := by ring
    calc |v i| = |(v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x| := by rw [← e]
      _ ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := abs_sub _ _
  linarith

theorem povm_sum (ρ : Matrix d d ℂ) {n : ℕ} (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    ∑ i, (M i * ρ).trace.re = ρ.trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul]

theorem cD_two {ι : Type*} [Fintype ι] (p q : ι → ℝ) : cD 2 p q = ENNReal.log (cQ 2 p q) := by
  unfold cD
  norm_num


section Cl
variable {ι : Type*} [Fintype ι]

theorem posPart_le_cPlusNorm (v : ι → ℝ) : ∑ i, max (v i) 0 ≤ cPlusNorm v := by
  unfold cPlusNorm
  have h : ∀ i, max (v i) 0 = (v i + |v i|) / 2 := by
    intro i
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have := le_abs_self (∑ i, v i)
  linarith

theorem cQ_top_of (x q : ι → ℝ) (i : ι) (hx : x i ≠ 0) (hq : q i = 0) : cQ 2 x q = ⊤ := by
  unfold cQ
  rw [ENNReal.sum_eq_top]
  exact ⟨i, Finset.mem_univ _, by rw [if_neg hx, if_pos hq, if_pos (by norm_num)]⟩


theorem cQ2_eq' (x q : ι → ℝ) (hq : ∀ x, 0 ≤ q x) (hxq : ∀ i, q i = 0 → x i = 0) :
    cQ 2 x q = ENNReal.ofReal (∑ i, if q i = 0 then 0 else x i ^ 2 / q i) := by
  have hnn : ∀ i, 0 ≤ (if q i = 0 then 0 else x i ^ 2 / q i) := by
    intro i; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hq i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
  unfold cQ
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hxi : x i = 0
  · rw [if_pos hxi]; split_ifs <;> simp [hxi]
  · have hqi : q i ≠ 0 := fun h => hxi (hxq i h)
    rw [if_neg hxi, if_neg hqi, if_neg hqi, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_two, div_eq_mul_inv]

theorem cPlusNorm_add (u v : ι → ℝ) : cPlusNorm (u + v) ≤ cPlusNorm u + cPlusNorm v := by
  unfold cPlusNorm
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have h1 := abs_add_le (∑ x, u x) (∑ x, v x)
  have h2 : ∑ x, |u x + v x| ≤ ∑ x, |u x| + ∑ x, |v x| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun x _ => abs_add_le _ _)
  linarith

theorem cPlusNorm_nonneg_eq (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) : cPlusNorm v = ∑ x, v x := by
  unfold cPlusNorm
  rw [Finset.sum_congr rfl (fun x _ => abs_of_nonneg (hv x)), abs_of_nonneg (Finset.sum_nonneg (fun x _ => hv x))]
  ring

theorem cDmax_le_of (x q : ι → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (h : ∀ y, x y ≤ lam * q y) :
    cDmax x q ≤ ENNReal.log (ENNReal.ofReal lam) := by
  unfold cDmax
  apply ENNReal.log_le_log
  have := iInf₂_le (f := fun (l : NNReal) (_ : ∀ y, x y ≤ (l : ℝ) * q y) => (l : ℝ≥0∞)) ⟨lam, hlam⟩ h
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hlam]
  rfl

/-- (66), first inequality, classical form -/
theorem c66a (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    cD2T ε p q + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ≤ cDmaxT ε p q := by
  unfold cDmaxT cSmoothInf
  refine le_iInf₂ (fun p' hp' => ?_)
  set A := cD2T ε p q + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) with hA
  suffices H : ∀ lam : NNReal, (∀ x, p' x ≤ (lam : ℝ) * q x) → A ≤ ENNReal.log (lam : ℝ≥0∞) by
    unfold cDmax
    calc A = ENNReal.log (EReal.exp A) := (EReal.log_exp A).symm
      _ ≤ _ := by
        apply ENNReal.log_le_log
        refine le_iInf₂ (fun lam hlam => ?_)
        rw [← ENNReal.log_le_log_iff, EReal.log_exp]
        exact H lam hlam
  intro lam hlam
  set s := ∑ x, min (p' x) (p x) with hsdef
  have hs : 1 - ε ≤ s := by
    have h1 : ∑ x, max ((p - p') x) 0 ≤ ε := (posPart_le_cPlusNorm _).trans hp'.2.2
    have h2 : ∀ x, max ((p - p') x) 0 = p x - min (p' x) (p x) := by
      intro x; simp only [Pi.sub_apply]
      rcases le_total (p' x) (p x) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    simp only [h2, Finset.sum_sub_distrib, hp1] at h1
    linarith
  have hspos : 0 < s := by linarith
  set c := (1 - ε) / s with hcdef
  have hc0 : 0 < c := div_pos (by linarith) hspos
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one hspos]; exact hs
  set p'' : ι → ℝ := fun x => c * min (p' x) (p x) with hp''def
  have hmin0 : ∀ x, 0 ≤ min (p' x) (p x) := fun x => le_min (hp'.1 x) (hp x)
  have hp''0 : ∀ x, 0 ≤ p'' x := fun x => mul_nonneg hc0.le (hmin0 x)
  have hp''le : ∀ x, p'' x ≤ min (p' x) (p x) := fun x => by
    have := hmin0 x; simp only [hp''def]; nlinarith
  have hsum'' : ∑ x, p'' x = 1 - ε := by
    simp only [hp''def]; rw [← Finset.mul_sum, ← hsdef, hcdef]; field_simp
  have hmem : p'' ∈ smoothSet ε p := by
    refine ⟨hp''0, by linarith, ?_⟩
    rw [cPlusNorm_nonneg_eq _ (fun x => by simp only [Pi.sub_apply]; linarith [hp''le x, min_le_right (p' x) (p x)])]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp1, hsum'']
    linarith
  have hlampos : 0 < (lam : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg lam) with h | h
    · exfalso
      have h' : (lam : ℝ) = 0 := h.symm
      have : ∀ x, p' x = 0 := fun x => by
        have := hlam x; rw [h', zero_mul] at this; linarith [hp'.1 x]
      have : s = 0 := by
        simp only [hsdef, this]
        exact Finset.sum_eq_zero (fun x _ => min_eq_left (hp x))
      linarith
    · exact h
  have hcQ : cQ 2 p'' q ≤ ENNReal.ofReal ((lam : ℝ) * (1 - ε)) := by
    rw [← hsum'', Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (NNReal.coe_nonneg lam) (hp''0 x))]
    unfold cQ
    refine Finset.sum_le_sum (fun x _ => ?_)
    split_ifs with h1 h2 h3
    · exact zero_le
    · exfalso
      have hpos : 0 < p'' x := lt_of_le_of_ne (hp''0 x) (Ne.symm h1)
      have : 0 < p' x := lt_of_lt_of_le hpos ((hp''le x).trans (min_le_left _ _))
      have := hlam x; rw [h2, mul_zero] at this; linarith
    · exfalso; norm_num at *
    · apply ENNReal.ofReal_le_ofReal
      have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm h2)
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, ← div_eq_mul_inv,
        div_le_iff₀ hqpos]
      have hb : p'' x ≤ (lam : ℝ) * q x := (hp''le x).trans ((min_le_left _ _).trans (hlam x))
      nlinarith [hp''0 x]
  have h1 : cD2T ε p q ≤ ((Real.log ((lam : ℝ) * (1 - ε)) : ℝ) : EReal) := by
    have : cD2T ε p q ≤ cD 2 p'' q := by unfold cD2T cSmoothInf; exact iInf₂_le _ hmem
    refine this.trans ?_
    rw [cD_two, ← ENNReal.log_ofReal_of_pos (mul_pos hlampos (by linarith))]
    exact ENNReal.log_le_log hcQ
  have e : Real.log ((lam : ℝ) * (1 - ε)) + Real.log (1 / (1 - ε)) = Real.log (lam : ℝ) := by
    rw [Real.log_mul hlampos.ne' (by linarith), one_div, Real.log_inv]; ring
  calc A ≤ ((Real.log ((lam : ℝ) * (1 - ε)) : ℝ) : EReal) + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) :=
        add_le_add h1 le_rfl
    _ = ((Real.log (lam : ℝ) : ℝ) : EReal) := by rw [← EReal.coe_add, e]
    _ = ENNReal.log (lam : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.log_ofReal_of_pos hlampos]

theorem quad_ineq (P δ : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ * P - (1 - δ) * P ^ 2 ≤ δ ^ 2 := by
  rcases le_or_gt δ (3 / 4) with h | h
  · nlinarith [sq_nonneg (2 * (1 - δ) * P - δ), sq_nonneg P]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hP1) hP0, mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hP1)]

/-- (68), classical form -/
theorem c68 (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε δ : ℝ)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (p' : ι → ℝ) (hp' : p' ∈ smoothSet ε p) :
    cDmaxT (ε + δ) p q ≤ cD 2 p' q + ((Real.log ((1 - δ) / δ) : ℝ) : EReal) := by
  rw [cD_two]
  by_cases hbad : ∃ x, p' x ≠ 0 ∧ q x = 0
  · obtain ⟨x, h1, h2⟩ := hbad
    rw [cQ_top_of p' q x h1 h2, ENNReal.log_top, EReal.top_add_coe]; exact le_top
  · push_neg at hbad
    have hbad' : ∀ x, q x = 0 → p' x = 0 := fun x hqx => by
      by_contra h; exact absurd hqx (hbad x h)
    set Qv := ∑ x, (if q x = 0 then 0 else p' x ^ 2 / q x) with hQv
    rw [cQ2_eq' p' q hq hbad']
    have hterm0 : ∀ x, 0 ≤ (if q x = 0 then 0 else p' x ^ 2 / q x) := by
      intro x; split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (hq x)
    have hQpos : 0 < Qv := by
      rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ => hterm0 x)) with h | h
      · exfalso
        have hz : ∀ x, p' x = 0 := by
          intro x
          by_cases hqx : q x = 0
          · exact hbad' x hqx
          · have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm0 x)).mp h.symm x (Finset.mem_univ _)
            rw [if_neg hqx] at this
            have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
            have : p' x ^ 2 = 0 := by
              rcases (div_eq_zero_iff.mp this) with h2 | h2
              · exact h2
              · exact absurd h2 hqx
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        have h2 := hp'.2.2
        have : p - p' = p := by funext x; simp [hz x]
        rw [this, cPlusNorm_nonneg_eq _ hp, hp1] at h2
        linarith
      · exact h
    set lam := Qv * ((1 - δ) / δ) with hlam
    have hlampos : 0 < lam := mul_pos hQpos (div_pos (by linarith) hδ0)
    set p'' : ι → ℝ := fun x => min (p' x) (lam * q x) with hp''def
    -- the excess mass above `lam * q` is at most `δ`
    have hexcess : ∑ x, max (p' x - lam * q x) 0 ≤ δ := by
      set B := Finset.univ.filter (fun x => lam * q x < p' x) with hB
      have hsplit : ∑ x, max (p' x - lam * q x) 0 = ∑ x ∈ B, (p' x - lam * q x) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs with h
        · exact max_eq_left (by linarith)
        · exact max_eq_right (by linarith)
      rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      set P := ∑ x ∈ B, p' x
      set Qb := ∑ x ∈ B, q x
      have hP0 : 0 ≤ P := Finset.sum_nonneg (fun x _ => hp'.1 x)
      have hP1 : P ≤ 1 := by
        calc P ≤ ∑ x, p' x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => hp'.1 x)
          _ ≤ 1 := hp'.2.1
      have hBq : ∀ x ∈ B, 0 < q x := by
        intro x hx
        rw [hB, Finset.mem_filter] at hx
        have h1 : 0 < p' x := lt_of_le_of_lt (mul_nonneg hlampos.le (hq x)) hx.2
        exact lt_of_le_of_ne (hq x) (fun h => absurd (hbad' x h.symm) (ne_of_gt h1))
      have hCS : P ^ 2 ≤ Qv * Qb := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun x => p' x / Real.sqrt (q x)) (fun x => Real.sqrt (q x))
        have e1 : ∑ x ∈ B, p' x / Real.sqrt (q x) * Real.sqrt (q x) = P :=
          Finset.sum_congr rfl (fun x hx => by
            rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hBq x hx)).ne'])
        have e2 : ∑ x ∈ B, (p' x / Real.sqrt (q x)) ^ 2 ≤ Qv := by
          calc ∑ x ∈ B, (p' x / Real.sqrt (q x)) ^ 2 = ∑ x ∈ B, (if q x = 0 then 0 else p' x ^ 2 / q x) :=
                Finset.sum_congr rfl (fun x hx => by
                  rw [if_neg (hBq x hx).ne', div_pow, Real.sq_sqrt (hBq x hx).le])
            _ ≤ Qv := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun x _ _ => hterm0 x)
        have e3 : ∑ x ∈ B, Real.sqrt (q x) ^ 2 = Qb :=
          Finset.sum_congr rfl (fun x hx => Real.sq_sqrt (hBq x hx).le)
        rw [e1, e3] at h
        have hQb0 : 0 ≤ Qb := Finset.sum_nonneg (fun x hx => (hBq x hx).le)
        nlinarith
      have hq_ineq := quad_ineq P δ hP0 hP1 hδ0 hδ1
      -- P - lam * Qb ≤ δ
      have h1 : lam * Qb * δ ≥ (1 - δ) * P ^ 2 := by
        have : lam * Qb * δ = (1 - δ) * (Qv * Qb) := by
          rw [hlam]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left hCS (by linarith)
      nlinarith
    have hp''0 : ∀ x, 0 ≤ p'' x := fun x => le_min (hp'.1 x) (mul_nonneg hlampos.le (hq x))
    have hmem : p'' ∈ smoothSet (ε + δ) p := by
      refine ⟨hp''0, ?_, ?_⟩
      · calc ∑ x, p'' x ≤ ∑ x, p' x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
          _ ≤ 1 := hp'.2.1
      · have hdec : p - p'' = (p - p') + (p' - p'') := by funext x; simp
        rw [hdec]
        refine (cPlusNorm_add _ _).trans ?_
        have hnn : ∀ x, 0 ≤ (p' - p'') x := fun x => by simp only [Pi.sub_apply]; linarith [min_le_left (p' x) (lam * q x)]
        rw [cPlusNorm_nonneg_eq _ hnn]
        have : ∀ x, (p' - p'') x = max (p' x - lam * q x) 0 := by
          intro x; simp only [Pi.sub_apply, hp''def]
          rcases le_total (p' x) (lam * q x) with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]
        simp only [this]
        linarith [hp'.2.2]
    have h1 : cDmaxT (ε + δ) p q ≤ cDmax p'' q := by unfold cDmaxT cSmoothInf; exact iInf₂_le _ hmem
    refine h1.trans ((cDmax_le_of p'' q lam hlampos.le (fun x => min_le_right _ _)).trans (le_of_eq ?_))
    rw [ENNReal.log_ofReal_of_pos hlampos, ENNReal.log_ofReal_of_pos hQpos, ← EReal.coe_add, hlam,
      Real.log_mul hQpos.ne' (div_pos (by linarith) hδ0).ne']

end Cl

theorem psd_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix d d ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem psd_rsmul (c : ℝ) (hc : 0 ≤ c) (A : Matrix d d ℂ) (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (by exact_mod_cast hc)

/-- (66), second inequality, per measurement -/
theorem q66b (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    cDmaxT ε (measMap M ρ) (measMap M σ) ≤ DH (1 - ε) ρ σ + ((Real.log (ε * (1 - ε)) : ℝ) : EReal) := by
  unfold DH
  set β := ⨅ (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧ ((1 - M') * ρ).trace.re ≤ 1 - ε),
    ENNReal.ofReal (M' * σ).trace.re with hβdef
  by_cases hβ0 : β = 0
  · rw [hβ0, ENNReal.log_zero, EReal.neg_bot, EReal.top_add_coe]; exact le_top
  have hβtop : β ≠ ⊤ := by
    have : β ≤ ENNReal.ofReal ((1 : Matrix d d ℂ) * σ).trace.re :=
      iInf₂_le (f := fun (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧
        ((1 - M') * ρ).trace.re ≤ 1 - ε) => ENNReal.ofReal (M' * σ).trace.re) 1
        ⟨Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.zero, by simp; linarith⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  set b := β.toReal with hbdef
  have hb : 0 < b := ENNReal.toReal_pos hβ0 hβtop
  have hβb : β = ENNReal.ofReal b := (ENNReal.ofReal_toReal hβtop).symm
  set lam := ε * (1 - ε) / b with hlamdef
  have hlampos : 0 < lam := div_pos (mul_pos hε0 (by linarith)) hb
  set p := measMap M ρ with hpdef
  set q := measMap M σ with hqdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => trace_psd_mul_nonneg (M i) ρ (hM.1 i) hρ.1
  have hq0 : ∀ i, 0 ≤ q i := fun i => trace_psd_mul_nonneg (M i) σ (hM.1 i) hσ
  have hp1 : ∑ i, p i = 1 := by
    simp only [hpdef, measMap]; rw [povm_sum ρ M hM, hρ.2, Complex.one_re]
  have hclaim : ∑ i, max (p i - lam * q i) 0 ≤ ε := by
    by_contra hgt
    push_neg at hgt
    set B := Finset.univ.filter (fun i => lam * q i < p i) with hB
    have hsplit : ∑ i, max (p i - lam * q i) 0 = ∑ i ∈ B, p i - lam * ∑ i ∈ B, q i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with h
      · exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    set P := ∑ i ∈ B, p i with hPdef
    set Qb := ∑ i ∈ B, q i with hQbdef
    rw [hsplit] at hgt
    have hQb0 : 0 ≤ Qb := Finset.sum_nonneg (fun i _ => hq0 i)
    have hPpos : 0 < P := by nlinarith
    have hP1 : P ≤ 1 := by
      rw [← hp1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hp0 i)
    set T : Matrix d d ℂ := ((ε / P : ℝ) : ℂ) • ∑ i ∈ B, M i with hT
    have hsumB : (∑ i ∈ B, M i) + ∑ i ∈ Finset.univ.filter (fun i => ¬ (lam * q i < p i)), M i = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hM.2]
    have hTpsd : T.PosSemidef :=
      psd_rsmul _ (div_nonneg hε0.le hPpos.le) _ (psd_sum B M (fun i _ => hM.1 i))
    have h1T : (1 - T).PosSemidef := by
      have e : 1 - T = (∑ i ∈ Finset.univ.filter (fun i => ¬ (lam * q i < p i)), M i) +
          ((1 - ε / P : ℝ) : ℂ) • ∑ i ∈ B, M i := by
        rw [← hsumB, hT]
        push_cast
        rw [sub_smul, one_smul]
        abel
      rw [e]
      refine (psd_sum _ M (fun i _ => hM.1 i)).add (psd_rsmul _ ?_ _ (psd_sum B M (fun i _ => hM.1 i)))
      rw [sub_nonneg, div_le_one hPpos]; nlinarith [mul_nonneg hlampos.le hQb0]
    have htrT : ∀ X : Matrix d d ℂ, (T * X).trace.re = ε / P * ∑ i ∈ B, (M i * X).trace.re := by
      intro X
      rw [hT, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Finset.sum_mul,
        Matrix.trace_sum, Complex.re_sum]
    have hfeas : T.PosSemidef ∧ (1 - T).PosSemidef ∧ ((1 - T) * ρ).trace.re ≤ 1 - ε := by
      refine ⟨hTpsd, h1T, ?_⟩
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re, htrT]
      have : ∑ i ∈ B, (M i * ρ).trace.re = P := rfl
      rw [this, div_mul_cancel₀ _ hPpos.ne']
    have hβle : β ≤ ENNReal.ofReal (T * σ).trace.re :=
      iInf₂_le (f := fun (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧
        ((1 - M') * ρ).trace.re ≤ 1 - ε) => ENNReal.ofReal (M' * σ).trace.re) T hfeas
    rw [htrT, hβb] at hβle
    have hbQ : b ≤ ε / P * Qb := by
      have h0 : 0 ≤ ε / P * Qb := mul_nonneg (div_nonneg hε0.le hPpos.le) hQb0
      exact (ENNReal.ofReal_le_ofReal_iff h0).mp hβle
    have hQbpos : 0 < Qb := by
      rcases eq_or_lt_of_le hQb0 with h | h
      · rw [← h, mul_zero] at hbQ; linarith
      · exact h
    have hlamQ : (1 - ε) * P ≤ lam * Qb := by
      rw [hlamdef, div_mul_eq_mul_div, le_div_iff₀ hb]
      have : b * P ≤ ε * Qb := by
        have := mul_le_mul_of_nonneg_right hbQ hPpos.le
        rw [show ε / P * Qb * P = ε * Qb by field_simp] at this
        exact this
      nlinarith
    nlinarith
  set p' : Fin n → ℝ := fun i => min (p i) (lam * q i) with hp'def
  have hp'0 : ∀ i, 0 ≤ p' i := fun i => le_min (hp0 i) (mul_nonneg hlampos.le (hq0 i))
  have hmem : p' ∈ smoothSet ε p := by
    refine ⟨hp'0, ?_, ?_⟩
    · calc ∑ i, p' i ≤ ∑ i, p i := Finset.sum_le_sum (fun i _ => min_le_left _ _)
        _ = 1 := hp1
    · have hnn : ∀ i, 0 ≤ (p - p') i := fun i => by simp only [Pi.sub_apply]; linarith [min_le_left (p i) (lam * q i)]
      rw [cPlusNorm_nonneg_eq _ hnn]
      have : ∀ i, (p - p') i = max (p i - lam * q i) 0 := by
        intro i; simp only [Pi.sub_apply, hp'def]
        rcases le_total (p i) (lam * q i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]
      simp only [this]
      exact hclaim
  have h1 : cDmaxT ε p q ≤ cDmax p' q := by unfold cDmaxT cSmoothInf; exact iInf₂_le _ hmem
  refine h1.trans ((cDmax_le_of p' q lam hlampos.le (fun i => min_le_right _ _)).trans (le_of_eq ?_))
  rw [ENNReal.log_ofReal_of_pos hlampos, hβb, ENNReal.log_ofReal_of_pos hb, ← EReal.coe_neg,
    ← EReal.coe_add, hlamdef, Real.log_div (mul_pos hε0 (by linarith)).ne' hb.ne']
  congr 1
  ring

/-- (67), per test -/
theorem q67 (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε δ : ℝ) (hδ0 : 0 < δ)
    (M' : Matrix d d ℂ) (h1 : M'.PosSemidef) (h2 : (1 - M').PosSemidef)
    (h3 : ((1 - M') * ρ).trace.re ≤ 1 - ε - δ) :
    -ENNReal.log (ENNReal.ofReal (M' * σ).trace.re) ≤ D2εM ε ρ σ + ((Real.log (1 / δ ^ 2) : ℝ) : EReal) := by
  set N : Fin 2 → Matrix d d ℂ := ![M', 1 - M'] with hNdef
  have hN : IsPOVM N := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact h1
      · exact h2
    · simp [hNdef, Fin.sum_univ_two]
  set p := measMap N ρ with hpdef
  set q := measMap N σ with hqdef
  have hp0 : p 0 = (M' * ρ).trace.re := by simp [hpdef, measMap, hNdef]
  have hq0 : q 0 = (M' * σ).trace.re := by simp [hqdef, measMap, hNdef]
  have hpge : ε + δ ≤ p 0 := by
    rw [hp0]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re] at h3
    linarith
  have hD : cD2T ε p q ≤ D2εM ε ρ σ := by
    unfold D2εM measured
    exact le_iSup_of_le 2 (le_iSup_of_le N (le_iSup_of_le hN le_rfl))
  have hcoord : ∀ p'' ∈ smoothSet ε p, δ ≤ p'' 0 := by
    intro p'' hp''
    have hc := coord_le_cPlusNorm (p - p'') 0
    have := (abs_le.mp (hc.trans hp''.2.2)).2
    simp only [Pi.sub_apply] at this
    linarith
  set t := (M' * σ).trace.re with htdef
  have ht0 : 0 ≤ t := trace_psd_mul_nonneg M' σ h1 hσ
  rcases eq_or_lt_of_le ht0 with ht | ht
  · -- t = 0: the measured divergence is infinite
    have htop : cD2T ε p q = ⊤ := by
      unfold cD2T cSmoothInf
      refine le_antisymm le_top (le_iInf₂ (fun p'' hp'' => ?_))
      rw [cD_two, cQ_top_of p'' q 0 (by linarith [hcoord p'' hp'']) (by rw [hq0]; exact ht.symm),
        ENNReal.log_top]
    rw [htop, top_le_iff] at hD
    rw [hD, EReal.top_add_coe]
    exact le_top
  · have hlow : ((Real.log (δ ^ 2 / t) : ℝ) : EReal) ≤ cD2T ε p q := by
      unfold cD2T cSmoothInf
      refine le_iInf₂ (fun p'' hp'' => ?_)
      rw [cD_two, ← ENNReal.log_ofReal_of_pos (div_pos (pow_pos hδ0 2) ht)]
      apply ENNReal.log_le_log
      have hpd := hcoord p'' hp''
      have hterm : ENNReal.ofReal (δ ^ 2 / t) ≤ (if p'' 0 = 0 then (0 : ℝ≥0∞) else
          if q 0 = 0 then (if (1 : ℝ) < 2 then ⊤ else 0) else
            ENNReal.ofReal (p'' 0 ^ (2 : ℝ) * q 0 ^ (1 - 2 : ℝ))) := by
        rw [if_neg (by linarith), if_neg (by rw [hq0]; exact ht.ne')]
        apply ENNReal.ofReal_le_ofReal
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ ht.le
        exact pow_le_pow_left₀ hδ0.le hpd 2
      unfold cQ
      refine hterm.trans ?_
      exact Finset.single_le_sum (f := fun x => if p'' x = 0 then (0 : ℝ≥0∞) else
          if q x = 0 then (if (1 : ℝ) < 2 then ⊤ else 0) else
            ENNReal.ofReal (p'' x ^ (2 : ℝ) * q x ^ (1 - 2 : ℝ))) (fun _ _ => zero_le) (Finset.mem_univ 0)
    rw [ENNReal.log_ofReal_of_pos ht, ← EReal.coe_neg]
    calc ((-Real.log t : ℝ) : EReal) = ((Real.log (δ ^ 2 / t) : ℝ) : EReal) + ((Real.log (1 / δ ^ 2) : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          rw [Real.log_div (pow_pos hδ0 2).ne' ht.ne', one_div, Real.log_inv]
          ring
      _ ≤ D2εM ε ρ σ + ((Real.log (1 / δ ^ 2) : ℝ) : EReal) := add_le_add (hlow.trans hD) le_rfl

end L9

/-- **Lemma 9** (Regula–Tomamichel, arXiv:2603.04493v5, Lemma 9, p. 20). For a quantum state `ρ`,
an operator `σ ≥ 0` (the paper: a quantum state), `ε ∈ (0, 1)` and `δ ∈ (0, 1 - ε)`:

* (66) `D_2^{ε,𝕄}(ρ‖σ) ≤ D_max^{ε,𝕄}(ρ‖σ) - log 1/(1-ε) ≤ D_H^{1-ε}(ρ‖σ) - log 1/(ε(1-ε)²)`;
* (67) `D_2^{ε,𝕄}(ρ‖σ) ≥ D_H^{1-ε-δ}(ρ‖σ) - log 1/δ²`;
* (68) `D_2^{ε,𝕄}(ρ‖σ) ≥ D_max^{ε+δ,𝕄}(ρ‖σ) - log (1-δ)/δ`.

All quantities in `EReal`; `log` natural. -/
theorem solution {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - ε) :
    D2εM ε ρ σ ≤ DmaxεM ε ρ σ - ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ∧
    DmaxεM ε ρ σ - ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ≤
      DH (1 - ε) ρ σ - ((Real.log (1 / (ε * (1 - ε) ^ 2)) : ℝ) : EReal) ∧
    DH (1 - ε - δ) ρ σ - ((Real.log (1 / δ ^ 2) : ℝ) : EReal) ≤ D2εM ε ρ σ ∧
    DmaxεM (ε + δ) ρ σ - ((Real.log ((1 - δ) / δ) : ℝ) : EReal) ≤ D2εM ε ρ σ
:= by
  have hδ1' : δ < 1 := by linarith
  have shift : ∀ (x : EReal) (a b : ℝ), x - (a : EReal) + (b : EReal) = x + ((b - a : ℝ) : EReal) := by
    intro x a b
    induction x using EReal.rec with
    | bot => simp
    | top => rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe x => rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hpm : ∀ {n : ℕ} (M : Fin n → Matrix d d ℂ), IsPOVM M →
      (∀ i, 0 ≤ measMap M ρ i) ∧ (∑ i, measMap M ρ i = 1) ∧ (∀ i, 0 ≤ measMap M σ i) := by
    intro n M hM
    refine ⟨fun i => L9.trace_psd_mul_nonneg (M i) ρ (hM.1 i) hρ.1, ?_,
      fun i => L9.trace_psd_mul_nonneg (M i) σ (hM.1 i) hσ⟩
    simp only [measMap]; rw [L9.povm_sum ρ M hM, hρ.2, Complex.one_re]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (66), first inequality
    unfold D2εM measured
    refine iSup_le (fun n => iSup_le (fun M => iSup_le (fun hM => ?_)))
    obtain ⟨hp0, hp1, hq0⟩ := hpm M hM
    rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    refine (L9.c66a _ _ hp0 hp1 hq0 ε hε0 hε1).trans ?_
    unfold DmaxεM measured
    exact le_iSup_of_le n (le_iSup_of_le M (le_iSup_of_le hM le_rfl))
  · -- (66), second inequality
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), shift]
    unfold DmaxεM measured
    refine iSup_le (fun n => iSup_le (fun M => iSup_le (fun hM => ?_)))
    refine (L9.q66b ρ σ hρ hσ ε hε0 hε1 M hM).trans (le_of_eq ?_)
    congr 2
    rw [Real.log_mul hε0.ne' (by linarith), one_div, Real.log_inv, one_div, Real.log_inv,
      Real.log_mul hε0.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  · -- (67)
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    unfold DH
    rw [EReal.neg_le]
    calc -(D2εM ε ρ σ + ((Real.log (1 / δ ^ 2) : ℝ) : EReal))
        = ENNReal.log (EReal.exp (-(D2εM ε ρ σ + ((Real.log (1 / δ ^ 2) : ℝ) : EReal)))) :=
          (EReal.log_exp _).symm
      _ ≤ _ := by
        apply ENNReal.log_le_log
        refine le_iInf₂ (fun M' hM' => ?_)
        rw [← ENNReal.log_le_log_iff, EReal.log_exp, EReal.neg_le]
        exact L9.q67 ρ σ hρ hσ ε δ hδ0 M' hM'.1 hM'.2.1 hM'.2.2
  · -- (68)
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    unfold DmaxεM measured
    refine iSup_le (fun n => iSup_le (fun M => iSup_le (fun hM => ?_)))
    obtain ⟨hp0, hp1, hq0⟩ := hpm M hM
    have h1 : cDmaxT (ε + δ) (measMap M ρ) (measMap M σ) ≤
        cD2T ε (measMap M ρ) (measMap M σ) + ((Real.log ((1 - δ) / δ) : ℝ) : EReal) := by
      rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
      unfold cD2T cSmoothInf
      refine le_iInf₂ (fun p' hp' => ?_)
      rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
      exact L9.c68 _ _ hp0 hp1 hq0 ε δ hε1 hδ0 hδ1' p' hp'
    refine h1.trans (add_le_add ?_ le_rfl)
    unfold D2εM measured
    exact le_iSup_of_le n (le_iSup_of_le M (le_iSup_of_le hM le_rfl))
