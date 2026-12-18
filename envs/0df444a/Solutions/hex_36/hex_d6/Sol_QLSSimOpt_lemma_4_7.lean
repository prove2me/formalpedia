-- Prove2me | solution 1 for QLSSimOpt.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:50:33.97542+00:00
-- url     : https://prove2.me/submissions/1036af57-5543-47c9-8691-1f9ba382cd1c

import Mathlib
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open QAlgorithms Matrix
open scoped ComplexConjugate

open QLSSimOpt

namespace L47

variable {γ : Type} [Fintype γ] [DecidableEq γ]

lemma act_eq (A : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act A v = Matrix.toEuclideanLin A v := rfl

lemma act_add_vec (A : Matrix γ γ ℂ) (v w : EuclideanSpace ℂ γ) :
    act A (v + w) = act A v + act A w := by
  simp only [act_eq, map_add]

lemma act_sub_vec (A : Matrix γ γ ℂ) (v w : EuclideanSpace ℂ γ) :
    act A (v - w) = act A v - act A w := by
  simp only [act_eq, map_sub]

lemma act_neg_vec (A : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act A (-v) = -act A v := by
  simp only [act_eq, map_neg]

lemma act_smul_vec (A : Matrix γ γ ℂ) (c : ℂ) (v : EuclideanSpace ℂ γ) :
    act A (c • v) = c • act A v := by
  simp only [act_eq, map_smul]

lemma act_zero_vec (A : Matrix γ γ ℂ) : act A (0 : EuclideanSpace ℂ γ) = 0 := by
  simp only [act_eq, map_zero]

lemma act_mul (A B : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_add_mat (A B : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (A + B) v = act A v + act B v := by
  simp [act, Matrix.add_mulVec]

lemma act_sub_mat (A B : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (A - B) v = act A v - act B v := by
  simp [act, Matrix.sub_mulVec]

lemma act_neg_mat (A : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (-A) v = -act A v := by
  simp [act, Matrix.neg_mulVec]

lemma act_smul_mat (c : ℂ) (A : Matrix γ γ ℂ) (v : EuclideanSpace ℂ γ) :
    act (c • A) v = c • act A v := by
  simp [act, Matrix.smul_mulVec]

lemma act_one (v : EuclideanSpace ℂ γ) : act (1 : Matrix γ γ ℂ) v = v := by
  simp [act]

lemma act_refl (e x : EuclideanSpace ℂ γ) :
    act (reflAbout e) x = (2 * inner ℂ e x) • e - x := by
  ext i
  simp [act, reflAbout, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    PiLp.inner_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma act_herm (P : Matrix γ γ ℂ) (hP : P.IsHermitian) (x y : EuclideanSpace ℂ γ) :
    inner ℂ (act P x) y = inner ℂ x (act P y) := by
  have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP) x y
  simpa [act_eq] using this

lemma norm_refl (e : EuclideanSpace ℂ γ) (he : ‖e‖ = 1) (x : EuclideanSpace ℂ γ) :
    ‖act (reflAbout e) x‖ = ‖x‖ := by
  rw [act_refl]
  have h1 : ‖(2 * inner ℂ e x) • e - x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, norm_smul, he, inner_smul_left, mul_one]
    have hc : (starRingEnd ℂ) (2 * inner ℂ e x) * inner ℂ e x =
        ((2 * ‖inner ℂ e x‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_ofNat, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hc]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, norm_mul, Complex.norm_ofNat]
    ring
  have h2 : 0 ≤ ‖(2 * inner ℂ e x) • e - x‖ := norm_nonneg _
  have h3 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖(2 * inner ℂ e x) • e - x‖ - ‖x‖),
    sq_nonneg (‖(2 * inner ℂ e x) • e - x‖ + ‖x‖)]

lemma norm_reflProj (P : Matrix γ γ ℂ) (hPP : P * P = P) (hP : P.IsHermitian)
    (x : EuclideanSpace ℂ γ) : ‖act (reflProj P) x‖ = ‖x‖ := by
  have hact : act (reflProj P) x = (2 : ℂ) • act P x - x := by
    rw [reflProj, act_sub_mat, act_smul_mat, act_one]
  have hin : inner ℂ (act P x) x = ((‖act P x‖ ^ 2 : ℝ) : ℂ) := by
    have : act P x = act P (act P x) := by rw [← act_mul, hPP]
    conv_lhs => rw [this]
    rw [act_herm P hP, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : ‖act (reflProj P) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hact, @norm_sub_sq ℂ, norm_smul, inner_smul_left, hin]
    simp only [map_ofNat, Complex.norm_ofNat]
    rw [show ((2 : ℂ) * ((‖act P x‖ ^ 2 : ℝ) : ℂ)) = ((2 * ‖act P x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have h2 : 0 ≤ ‖act (reflProj P) x‖ := norm_nonneg _
  have h3 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖act (reflProj P) x‖ - ‖x‖), sq_nonneg (‖act (reflProj P) x‖ + ‖x‖)]

lemma bound_inner (κ s ŝ p u : ℝ) (hκ : 2 ≤ κ) (hs1 : 1 ≤ s)
    (hŝ1 : 3 * s / 8 ≤ ŝ) (hŝ2 : ŝ ≤ 5 * s / 2) (hu : 0 < u) (hpu : p = u ^ 2)
    (hp_le_half : p ≤ 1 / 2) (hpk_le : p * κ ^ 2 ≤ s ^ 2) (hpk_ge : s ^ 2 / 2 ≤ p * κ ^ 2) :
    1 / 100 * (256 * ŝ ^ 2 + p * (κ ^ 2 - 256 * ŝ ^ 2)) ≤
      u * (32 * ŝ * κ + 256 * ŝ ^ 2 - p * (κ + 16 * ŝ) ^ 2) := by
  have hκpos : 0 < κ := by linarith
  have hŝpos : 0 < ŝ := by linarith
  have hp_nn : 0 ≤ p := by rw [hpu]; positivity
  have h3 : s ^ 2 ≤ 64 * ŝ ^ 2 / 9 := by
    have : s ≤ 8 * ŝ / 3 := by linarith
    have hs0 : 0 ≤ s := by linarith
    nlinarith
  have hN'ge : 16 * ŝ * κ ≤ 32 * ŝ * κ + 256 * ŝ ^ 2 - p * (κ + 16 * ŝ) ^ 2 := by
    have h1 : 0 ≤ 16 * ŝ * κ * (1 - 2 * p) := by
      have : 0 ≤ 1 - 2 * p := by linarith
      positivity
    have h2 : 128 * ŝ ^ 2 ≤ 256 * ŝ ^ 2 * (1 - p) := by
      have : 0 ≤ ŝ ^ 2 * (1 / 2 - p) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have e : 32 * ŝ * κ + 256 * ŝ ^ 2 - p * (κ + 16 * ŝ) ^ 2 =
        16 * ŝ * κ + 16 * ŝ * κ * (1 - 2 * p) + 256 * ŝ ^ 2 * (1 - p) - p * κ ^ 2 := by ring
    rw [e]
    linarith
  have huk : ŝ / 5 ≤ u * κ := by
    have h1 : (ŝ / 5) ^ 2 ≤ (u * κ) ^ 2 := by
      have e : (u * κ) ^ 2 = p * κ ^ 2 := by rw [hpu]; ring
      rw [e]
      have : (2 * ŝ / 5) ^ 2 ≤ s ^ 2 := by
        have : 2 * ŝ / 5 ≤ s := by linarith
        have h0 : 0 ≤ 2 * ŝ / 5 := by positivity
        exact pow_le_pow_left₀ h0 this 2
      have e2 : (ŝ / 5) ^ 2 = (2 * ŝ / 5) ^ 2 / 4 := by ring
      rw [e2]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hD'le : 256 * ŝ ^ 2 + p * (κ ^ 2 - 256 * ŝ ^ 2) ≤ 256 * ŝ ^ 2 + 64 * ŝ ^ 2 / 9 := by
    have : 0 ≤ p * ŝ ^ 2 := mul_nonneg hp_nn (sq_nonneg _)
    have e : p * (κ ^ 2 - 256 * ŝ ^ 2) = p * κ ^ 2 - 256 * (p * ŝ ^ 2) := by ring
    rw [e]
    linarith
  have h4 : u * (16 * ŝ * κ) ≤ u * (32 * ŝ * κ + 256 * ŝ ^ 2 - p * (κ + 16 * ŝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hN'ge hu.le
  have h5 : 16 * ŝ * (ŝ / 5) ≤ 16 * ŝ * (u * κ) := by
    apply mul_le_mul_of_nonneg_left huk; positivity
  have e : u * (16 * ŝ * κ) = 16 * ŝ * (u * κ) := by ring
  have h6 : 0 ≤ ŝ ^ 2 := sq_nonneg _
  have e2 : 16 * ŝ * (ŝ / 5) = 16 / 5 * ŝ ^ 2 := by ring
  linarith

lemma bound_q (κ ŝ r p D : ℝ) (hκpos : 0 < κ) (hŝpos : 0 < ŝ)
    (hr_eq : r = (κ - 16 * ŝ) / (κ + 16 * ŝ)) (hp_pos : 0 < p) (hp_le_half : p ≤ 1 / 2)
    (hD_alt : D = (1 - r) ^ 2 * (1 - p) + p * (1 + r) ^ 2) (hr1 : -1 < r) (hr2 : r < 1) :
    (1 - r ^ 2) / D ≤ 1 / 8 * κ / ŝ := by
  have hm_pos : 0 < κ + 16 * ŝ := by linarith
  have h1r : 1 - r = 32 * ŝ / (κ + 16 * ŝ) := by rw [hr_eq]; field_simp; ring
  have h1r' : 1 + r = 2 * κ / (κ + 16 * ŝ) := by rw [hr_eq]; field_simp; ring
  have hDge : (1 - r) ^ 2 / 2 ≤ D := by
    rw [hD_alt]
    have h1 := mul_nonneg (sq_nonneg (1 - r)) (by linarith : (0:ℝ) ≤ 1 / 2 - p)
    have h2 := mul_nonneg hp_pos.le (sq_nonneg (1 + r))
    have e : (1 - r) ^ 2 * (1 - p) + p * (1 + r) ^ 2 - (1 - r) ^ 2 / 2 =
        (1 - r) ^ 2 * (1 / 2 - p) + p * (1 + r) ^ 2 := by ring
    linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hnum : 0 ≤ 1 - r ^ 2 := by
    have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [this]; apply mul_nonneg <;> linarith
  have hA : (1 - r ^ 2) / D ≤ (1 - r ^ 2) / ((1 - r) ^ 2 / 2) :=
    div_le_div_of_nonneg_left hnum (by positivity) hDge
  have hB : (1 - r ^ 2) / ((1 - r) ^ 2 / 2) = 1 / 8 * κ / ŝ := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, h1r, h1r']
    field_simp
    ring
  linarith

end L47

open L47


theorem solution :
    ∃ c C : ℝ, 0 < c ∧
      ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (P : Matrix γ γ ℂ) (e : EuclideanSpace ℂ γ)
        (κ s ŝ : ℝ),
        P * P = P → P.IsHermitian → ‖e‖ = 1 → 2 ≤ κ → 1 ≤ s → s ≤ κ →
        3 * s / 8 ≤ ŝ → ŝ ≤ 5 * s / 2 →
        s ^ 2 / (2 * κ ^ 2) ≤ ‖act P e‖ ^ 2 → ‖act P e‖ ^ 2 ≤ min (s ^ 2 / κ ^ 2) (1 / 2) →
          -1 < rParam κ ŝ ∧ rParam κ ŝ < 1 ∧
          (inner ℂ (normalizedVec (act P e))
              (prepPsi (rParam κ ŝ) (twoReflU (reflAbout e) P) e)).im = 0 ∧
          c ≤ (inner ℂ (normalizedVec (act P e))
              (prepPsi (rParam κ ŝ) (twoReflU (reflAbout e) P) e)).re ∧
          (∃ x y : ℝ, prepQ (rParam κ ŝ) (twoReflU (reflAbout e) P) e =
            (x : ℂ) • act P e + (y : ℂ) • act (1 - P) e) ∧
          ‖prepQ (rParam κ ŝ) (twoReflU (reflAbout e) P) e‖ ^ 2 ≤ C * κ / ŝ := by
  refine ⟨1 / 100, 1 / 8, by norm_num, ?_⟩
  intro γ _ _ P e κ s ŝ hPP hPH he hκ hs1 hsκ hŝ1 hŝ2 hp1 hp2
  have hκpos : 0 < κ := by linarith
  have hŝpos : 0 < ŝ := by linarith
  set a : EuclideanSpace ℂ γ := act P e with ha_def
  set b : EuclideanSpace ℂ γ := act (1 - P) e with hb_def
  set p : ℝ := ‖a‖ ^ 2 with hp_def
  set r : ℝ := rParam κ ŝ with hr_def
  set U : Matrix γ γ ℂ := twoReflU (reflAbout e) P with hU_def
  have hr_eq : r = (κ - 16 * ŝ) / (κ + 16 * ŝ) := by rw [hr_def]; rfl
  clear_value a b p r U
  have hp_le_half : p ≤ 1 / 2 := le_trans hp2 (min_le_right _ _)
  have hp_le_s : p ≤ s ^ 2 / κ ^ 2 := le_trans hp2 (min_le_left _ _)
  have hp_ge : s ^ 2 / (2 * κ ^ 2) ≤ p := hp1
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
  have hr1 : -1 < r := by
    rw [hr_eq, lt_div_iff₀ (by linarith)]; linarith
  have hr2 : r < 1 := by
    rw [hr_eq, div_lt_iff₀ (by linarith)]; linarith
  -- basic vector facts
  have he_ab : e = a + b := by
    simp only [ha_def, hb_def, act_sub_mat, act_one]; abel
  have hPa : act P a = a := by rw [ha_def, ← act_mul, hPP]
  have hPb : act P b = 0 := by
    rw [hb_def, act_sub_mat, act_one, act_sub_vec, ← ha_def, hPa, sub_self]
  have hab : inner ℂ a b = 0 := by
    rw [ha_def, act_herm P hPH, hPb, inner_zero_right]
  have hba : inner ℂ b a = 0 := by
    rw [← inner_conj_symm, hab, map_zero]
  have haa : inner ℂ a a = (p : ℂ) := by
    rw [hp_def, inner_self_eq_norm_sq_to_K]; norm_cast
  have hnorm_e : ‖e‖ ^ 2 = p + ‖b‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) a b hab
    rw [he_ab, hp_def]; simp only [sq]; linarith [this]
  have hbb_norm : ‖b‖ ^ 2 = 1 - p := by rw [he] at hnorm_e; linarith
  have hbb : inner ℂ b b = ((1 - p : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← hbb_norm]; norm_cast
  have hea : inner ℂ e a = (p : ℂ) := by
    rw [he_ab, inner_add_left, haa, hba, add_zero]
  have heb : inner ℂ e b = ((1 - p : ℝ) : ℂ) := by
    rw [he_ab, inner_add_left, hab, hbb, zero_add]
  -- the two reflections on a and b
  have hRPa : act (reflProj P) a = a := by
    rw [reflProj, act_sub_mat, act_smul_mat, act_one, hPa]; module
  have hRPb : act (reflProj P) b = -b := by
    rw [reflProj, act_sub_mat, act_smul_mat, act_one, hPb, smul_zero, zero_sub]
  have hUa : act U a = (1 - 2 * (p : ℂ)) • a - (2 * (p : ℂ)) • b := by
    rw [hU_def, twoReflU, act_neg_mat, act_mul, hRPa, act_refl, hea, he_ab]
    module
  have hUb : act U b = (2 * (1 - (p : ℂ))) • a + (1 - 2 * (p : ℂ)) • b := by
    rw [hU_def, twoReflU, act_neg_mat, act_mul, hRPb, act_neg_vec, act_refl, heb, he_ab]
    push_cast
    module
  -- U preserves norms
  have hU_norm : ∀ x : EuclideanSpace ℂ γ, ‖act U x‖ = ‖x‖ := by
    intro x
    rw [hU_def, twoReflU, act_neg_mat, act_mul, norm_neg, norm_refl e he, norm_reflProj P hPP hPH]
  -- the resolvent
  set M : Matrix γ γ ℂ := 1 - (r : ℂ) • U with hM_def
  clear_value M
  have hMdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    set w' : EuclideanSpace ℂ γ := WithLp.toLp 2 w with hw'_def
    have hw' : act M w' = 0 := by
      simp only [act, hw'_def, WithLp.ofLp_toLp, hw]; rfl
    have hfix : w' = (r : ℂ) • act U w' := by
      rw [hM_def, act_sub_mat, act_one, act_smul_mat] at hw'
      exact sub_eq_zero.mp hw'
    have hn : ‖w'‖ = |r| * ‖w'‖ := by
      conv_lhs => rw [hfix]
      rw [norm_smul, hU_norm, Complex.norm_real, Real.norm_eq_abs]
    have hw'0 : w' ≠ 0 := by
      intro h
      apply hw0
      have : WithLp.ofLp w' = WithLp.ofLp (0 : EuclideanSpace ℂ γ) := by rw [h]
      simpa [hw'_def] using this
    have hpos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'0
    have habs : |r| < 1 := abs_lt.mpr ⟨hr1, hr2⟩
    have h0 : 0 < (1 - |r|) * ‖w'‖ := mul_pos (by linarith) hpos
    have h00 : (1 - |r|) * ‖w'‖ = ‖w'‖ - |r| * ‖w'‖ := by ring
    linarith
  -- explicit preimage of e
  set D : ℝ := (1 - r) ^ 2 + 4 * r * p with hD_def
  clear_value D
  have hD_alt : D = (1 - r) ^ 2 * (1 - p) + p * (1 + r) ^ 2 := by rw [hD_def]; ring
  have hD_pos : 0 < D := by
    rw [hD_alt]
    have h1 : 0 ≤ (1 - r) ^ 2 * (1 - p) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 < p * (1 + r) ^ 2 := mul_pos hp_pos (pow_pos (by linarith) 2)
    linarith
  set α : ℝ := (1 + r) / D with hα_def
  set β : ℝ := (1 - r) / D with hβ_def
  clear_value α β
  set v₀ : EuclideanSpace ℂ γ := (α : ℂ) • a + (β : ℂ) • b with hv₀_def
  clear_value v₀
  have hMv : act M v₀ = e := by
    have h1 : act M v₀ = ((α : ℂ) - r * ((α : ℂ) * (1 - 2 * p) + (β : ℂ) * (2 * (1 - p)))) • a +
        ((β : ℂ) - r * ((α : ℂ) * (-(2 * p)) + (β : ℂ) * (1 - 2 * p))) • b := by
      rw [hM_def, act_sub_mat, act_one, act_smul_mat, hv₀_def, act_add_vec, act_smul_vec,
        act_smul_vec, hUa, hUb]
      module
    have hcA : ((α : ℂ) - r * ((α : ℂ) * (1 - 2 * p) + (β : ℂ) * (2 * (1 - p)))) = 1 := by
      have : (α - r * (α * (1 - 2 * p) + β * (2 * (1 - p)))) = 1 := by
        rw [hα_def, hβ_def]; field_simp; rw [hD_def]; ring
      exact_mod_cast this
    have hcB : ((β : ℂ) - r * ((α : ℂ) * (-(2 * p)) + (β : ℂ) * (1 - 2 * p))) = 1 := by
      have : (β - r * (α * (-(2 * p)) + β * (1 - 2 * p))) = 1 := by
        rw [hα_def, hβ_def]; field_simp; rw [hD_def]; ring
      exact_mod_cast this
    rw [h1, hcA, hcB, one_smul, one_smul, he_ab]
  have hMinv : act M⁻¹ e = v₀ := by
    rw [← hMv, ← act_mul, Matrix.nonsing_inv_mul M hMdet, act_one]
  -- the catalyst q
  have hq : prepQ r U e = ((Real.sqrt (1 - r ^ 2) * α : ℝ) : ℂ) • a +
      ((Real.sqrt (1 - r ^ 2) * β : ℝ) : ℂ) • b := by
    rw [prepQ, ← hM_def, hMinv, hv₀_def]
    push_cast
    module
  -- the output ψ
  obtain ⟨cA, hcA_def⟩ : ∃ x : ℝ, x = α * (1 - 2 * p) + β * (2 * (1 - p)) - r * α := ⟨_, rfl⟩
  obtain ⟨cB, hcB_def⟩ : ∃ x : ℝ, x = α * (-(2 * p)) + β * (1 - 2 * p) - r * β := ⟨_, rfl⟩
  have hψ : prepPsi r U e = (cA : ℂ) • a + (cB : ℂ) • b := by
    have h1 : prepPsi r U e = act (U - (r : ℂ) • 1) (act M⁻¹ e) := by
      rw [prepPsi, act_mul, ← hM_def]
    rw [h1, hMinv, act_sub_mat, act_smul_mat, act_one, hv₀_def,
      act_add_vec, act_smul_vec, act_smul_vec, hUa, hUb, hcA_def, hcB_def]
    push_cast
    module
  have hna : ‖a‖ = Real.sqrt p := by
    rw [hp_def, Real.sqrt_sq (norm_nonneg _)]
  have hna_pos : 0 < ‖a‖ := by rw [hna]; exact Real.sqrt_pos.mpr hp_pos
  have hinner : inner ℂ (normalizedVec a) (prepPsi r U e) = ((cA * ‖a‖ : ℝ) : ℂ) := by
    rw [hψ, normalizedVec, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      haa, hab, Complex.conj_ofReal, mul_zero, add_zero]
    have : ‖a‖⁻¹ * (cA * p) = cA * ‖a‖ := by
      rw [hp_def]; field_simp [hna_pos.ne']
    rw [← this]; push_cast; ring
  -- numerical facts
  have hpk_le : p * κ ^ 2 ≤ s ^ 2 := (le_div_iff₀ (by positivity)).mp hp_le_s
  have hpk_ge : s ^ 2 / 2 ≤ p * κ ^ 2 := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * κ ^ 2)).mp hp_ge
    linarith
  have hs_le : s ≤ 8 * ŝ / 3 := by linarith
  have hs_ge : 2 * ŝ / 5 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hm_pos : 0 < κ + 16 * ŝ := by linarith
  refine ⟨hr1, hr2, ?_, ?_, ?_, ?_⟩
  · rw [hinner, Complex.ofReal_im]
  · rw [hinner, Complex.ofReal_re]
    have hcA_val : cA = (3 - 4 * p - 2 * r - r ^ 2) / D := by
      rw [hcA_def, hα_def, hβ_def]; field_simp; ring
    have hD_k : D = 4 * (256 * ŝ ^ 2 + p * (κ ^ 2 - 256 * ŝ ^ 2)) / (κ + 16 * ŝ) ^ 2 := by
      rw [hD_def, hr_eq]; field_simp; ring
    have hN_k : 3 - 4 * p - 2 * r - r ^ 2 =
        4 * (32 * ŝ * κ + 256 * ŝ ^ 2 - p * (κ + 16 * ŝ) ^ 2) / (κ + 16 * ŝ) ^ 2 := by
      rw [hr_eq]; field_simp; ring
    have hD'pos : 0 < 256 * ŝ ^ 2 + p * (κ ^ 2 - 256 * ŝ ^ 2) := by
      have : 0 < 256 * ŝ ^ 2 * (1 - p) := by
        have : 0 < 1 - p := by linarith
        positivity
      have h2 := mul_nonneg hp_pos.le (sq_nonneg κ)
      have e : 256 * ŝ ^ 2 + p * (κ ^ 2 - 256 * ŝ ^ 2) = 256 * ŝ ^ 2 * (1 - p) + p * κ ^ 2 := by ring
      rw [e]; linarith
    have hval : cA * ‖a‖ = ‖a‖ * (32 * ŝ * κ + 256 * ŝ ^ 2 - p * (κ + 16 * ŝ) ^ 2) /
        (256 * ŝ ^ 2 + p * (κ ^ 2 - 256 * ŝ ^ 2)) := by
      rw [hcA_val, hN_k, hD_k]; field_simp
    rw [hval, le_div_iff₀ hD'pos]
    exact bound_inner κ s ŝ p ‖a‖ hκ hs1 hŝ1 hŝ2 hna_pos hp_def hp_le_half hpk_le hpk_ge
  · exact ⟨Real.sqrt (1 - r ^ 2) * α, Real.sqrt (1 - r ^ 2) * β, hq⟩
  · have hq_norm : ‖prepQ r U e‖ ^ 2 = (1 - r ^ 2) / D := by
      rw [hq]
      have horth : inner ℂ (((Real.sqrt (1 - r ^ 2) * α : ℝ) : ℂ) • a)
          (((Real.sqrt (1 - r ^ 2) * β : ℝ) : ℂ) • b) = 0 := by
        rw [inner_smul_left, inner_smul_right, hab]; simp
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
      rw [sq, h, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := by
        apply Real.sq_sqrt
        have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        rw [this]; apply mul_nonneg <;> linarith
      have e1 : |Real.sqrt (1 - r ^ 2) * α| * ‖a‖ * (|Real.sqrt (1 - r ^ 2) * α| * ‖a‖) =
          (1 - r ^ 2) * α ^ 2 * p := by
        rw [show |Real.sqrt (1 - r ^ 2) * α| * ‖a‖ * (|Real.sqrt (1 - r ^ 2) * α| * ‖a‖) =
          (|Real.sqrt (1 - r ^ 2) * α| * |Real.sqrt (1 - r ^ 2) * α|) * ‖a‖ ^ 2 by ring,
          abs_mul_abs_self, hp_def]
        rw [show Real.sqrt (1 - r ^ 2) * α * (Real.sqrt (1 - r ^ 2) * α) =
          Real.sqrt (1 - r ^ 2) ^ 2 * α ^ 2 by ring, hsq]
      have e2 : |Real.sqrt (1 - r ^ 2) * β| * ‖b‖ * (|Real.sqrt (1 - r ^ 2) * β| * ‖b‖) =
          (1 - r ^ 2) * β ^ 2 * (1 - p) := by
        rw [show |Real.sqrt (1 - r ^ 2) * β| * ‖b‖ * (|Real.sqrt (1 - r ^ 2) * β| * ‖b‖) =
          (|Real.sqrt (1 - r ^ 2) * β| * |Real.sqrt (1 - r ^ 2) * β|) * ‖b‖ ^ 2 by ring,
          abs_mul_abs_self, hbb_norm]
        rw [show Real.sqrt (1 - r ^ 2) * β * (Real.sqrt (1 - r ^ 2) * β) =
          Real.sqrt (1 - r ^ 2) ^ 2 * β ^ 2 by ring, hsq]
      rw [e1, e2, hα_def, hβ_def]
      field_simp
      rw [hD_def]; ring
    rw [hq_norm]
    exact bound_q κ ŝ r p D hκpos hŝpos hr_eq hp_pos hp_le_half hD_alt hr1 hr2
