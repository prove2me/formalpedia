-- Prove2me | solution 1 for ShadowBootstrap.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T19:28:13.536933+00:00
-- url     : https://prove2.me/submissions/b7c44c8d-fee9-49da-8a2c-6d8377483714

import Mathlib
import Definitions.hex_a9.hex_c0.Def_ShadowBootstrap_stagesExpect

open scoped ComplexOrder Matrix
open Classical

open ClassicalShadow.Linear
open scoped Matrix

namespace ShadowBootstrap

variable {n : ℕ} {u v w : Bits n → ℂ}

theorem braket_add_left : braket (u + v) w = braket u w + braket v w := by
  unfold braket
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [Pi.add_apply, add_mul]

theorem braket_add_right : braket u (v + w) = braket u v + braket u w := by
  unfold braket
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [Pi.add_apply, mul_add]

theorem braket_sub_right : braket u (v - w) = braket u v - braket u w := by
  unfold braket
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [Pi.sub_apply, mul_sub]

theorem braket_smul_right (c : ℂ) : braket u (c • v) = c * braket u v := by
  unfold braket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp [Pi.smul_apply, smul_eq_mul]
  ring

theorem braket_self_eq (v : Bits n → ℂ) : braket v v = (vnormSq v : ℂ) := by
  unfold braket vnormSq
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Complex.ofReal_pow]
  have h : star (v z) * v z = ((Complex.normSq (v z) : ℝ) : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj (v z)
  rw [h, Complex.normSq_eq_norm_sq]
  simp

-- ketbra mulVec identities
theorem ketbra_mulVec (a b x : Bits n → ℂ) :
    (ketbra a b).mulVec x = braket b x • a := by
  funext z
  simp only [ketbra, Matrix.mulVec, Matrix.vecMulVec, Pi.smul_apply, smul_eq_mul, dotProduct, braket, Matrix.of_apply, Pi.star_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem mulVec_add_apply (A B : Op n) (x : Bits n → ℂ) :
    (A + B).mulVec x = A.mulVec x + B.mulVec x := by
  funext z
  simp only [Matrix.mulVec, Matrix.add_apply, Pi.add_apply, dotProduct, add_mul]
  rw [Finset.sum_add_distrib]

theorem mulVec_sub_apply (A B : Op n) (x : Bits n → ℂ) :
    (A - B).mulVec x = A.mulVec x - B.mulVec x := by
  funext z
  simp only [Matrix.mulVec, Matrix.sub_apply, Pi.sub_apply, sub_mul, dotProduct]
  rw [Finset.sum_sub_distrib]

-- stageTilde identity: (ketbra σprev σprev + D) mulVec σ₀ = braket σprev σ₀ • σprev + D.mulVec σ₀
theorem stageTilde_apply (σ₀ σprev : Bits n → ℂ) (D : Op n) :
    stageTilde σ₀ σprev D = braket σprev σ₀ • σprev + D.mulVec σ₀ := by
  unfold stageTilde
  rw [mulVec_add_apply, ketbra_mulVec]

theorem stageError_apply (ψ σ₀ σprev : Bits n → ℂ) (D : Op n) :
    stageError ψ σ₀ σprev D = D.mulVec σ₀ - (braket ψ σ₀ • ψ - braket σprev σ₀ • σprev) := by
  unfold stageError
  rw [mulVec_sub_apply, mulVec_sub_apply, ketbra_mulVec, ketbra_mulVec]

-- Let t = stageTilde, a = braket ψ σ₀, e = stageError. Then braket ψ t = a + braket ψ e
theorem braket_tilde (ψ σ₀ σprev : Bits n → ℂ) (D : Op n) (hψ : IsUnitVec ψ) :
    braket ψ (stageTilde σ₀ σprev D) =
      braket ψ σ₀ + braket ψ (stageError ψ σ₀ σprev D) := by
  have hψψ : braket ψ ψ = (1 : ℂ) := by
    rw [braket_self_eq, hψ]; simp
  have hσψ : braket ψ σprev * braket σprev σ₀ = braket ψ σprev * braket σprev σ₀ := rfl
  rw [stageTilde_apply, braket_add_right, braket_smul_right, stageError_apply,
    braket_sub_right, braket_sub_right, braket_smul_right, braket_smul_right, hψψ]
  ring

theorem braket_sub_left : braket (u - v) w = braket u w - braket v w := by
  unfold braket
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [Pi.sub_apply, sub_mul]

theorem braket_smul_left (c : ℂ) : braket (c • u) v = star c * braket u v := by
  unfold braket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem braket_conj_symm : braket u v = star (braket v u) := by
  simp only [braket, Complex.star_def] at *
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp [mul_comm]

theorem vnormSq_nonneg (x : Bits n → ℂ) : 0 ≤ vnormSq x := by
  unfold vnormSq
  exact Finset.sum_nonneg fun z _ => sq_nonneg _

theorem vnormSq_smul (c : ℂ) (x : Bits n → ℂ) :
    vnormSq (c • x) = ‖c‖ ^ 2 * vnormSq x := by
  have h : braket (c • x) (c • x) = ((‖c‖ ^ 2 * vnormSq x : ℝ) : ℂ) := by
    rw [braket_smul_left, braket_smul_right, braket_self_eq]
    have hcc : star c * c = ((‖c‖ : ℂ)) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    rw [Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (vnormSq x : ℂ) * hcc
  rw [braket_self_eq] at h
  exact Complex.ofReal_injective h

theorem vnormSq_sub_smul_braket (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) (x : Bits n → ℂ) :
    vnormSq (x - braket ψ x • ψ) = vnormSq x - ‖braket ψ x‖ ^ 2 := by
  set c := braket ψ x with hc
  have hψψ : braket ψ ψ = (1 : ℂ) := by rw [braket_self_eq, hψ]; simp
  have hxx : braket x ψ = star c := by
    rw [braket_conj_symm, hc]
  have h : braket (x - c • ψ) (x - c • ψ) = ((vnormSq x - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [braket_sub_left, braket_sub_right, braket_sub_right, braket_smul_right, braket_smul_left,
      braket_smul_right, braket_smul_left, braket_self_eq, hψψ, hxx]
    rw [Complex.ofReal_sub, Complex.ofReal_pow]
    have hcc : star c * c = ((‖c‖ : ℂ)) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    have hcc2 : c * star c = ((‖c‖ : ℂ)) ^ 2 := by rw [mul_comm]; exact hcc
    linear_combination -hcc2
  rw [braket_self_eq] at h
  exact Complex.ofReal_injective h

theorem norm_braket_sq_le (ψ e : Bits n → ℂ) :
    ‖braket ψ e‖ ^ 2 ≤ vnormSq ψ * vnormSq e := by
  have h1 : ‖braket ψ e‖ ≤ ∑ z, ‖ψ z‖ * ‖e z‖ := by
    unfold braket
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro z _
    simp
  have h2 : (∑ z, ‖ψ z‖ * ‖e z‖) ^ 2 ≤ (∑ z, ‖ψ z‖ ^ 2) * (∑ z, ‖e z‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hnn : 0 ≤ ∑ z, ‖ψ z‖ * ‖e z‖ :=
    Finset.sum_nonneg fun z _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  unfold vnormSq
  exact h2

theorem vnormSq_eq_zero_iff (x : Bits n → ℂ) :
    vnormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext z
    unfold vnormSq at h
    have hz : ‖x z‖ ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (‖x z‖))).1 h z (Finset.mem_univ z)
      simpa using this
    simp at hz
    simp [hz]
  · intro h; rw [h]; simp [vnormSq]


theorem braket_self_smul_add (ψ w : Bits n → ℂ) (hψ : IsUnitVec ψ)
    (hw : braket ψ w = 0) (c : ℂ) :
    vnormSq (c • ψ + w) = ‖c‖ ^ 2 + vnormSq w := by
  have h : braket (c • ψ + w) (c • ψ + w) = (((‖c‖ ^ 2 + vnormSq w : ℝ)) : ℂ) := by
    rw [braket_add_left, braket_add_right, braket_add_right, braket_smul_left, braket_smul_right,
      braket_smul_left, braket_smul_right, hw]
    have hψψ : braket ψ ψ = (1 : ℂ) := by rw [braket_self_eq, hψ]; simp
    rw [hψψ, braket_self_eq]
    have hcc : star c * c = ((‖c‖ : ℂ)) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    have hw2 : braket w ψ = 0 := by
      rw [braket_conj_symm, hw]; simp
    simp only [hw, hw2, mul_zero, add_zero, zero_add]
    rw [Complex.ofReal_add, Complex.ofReal_pow]
    linear_combination hcc
  rw [braket_self_eq] at h
  exact Complex.ofReal_injective h

theorem normSq_add_real (a d : ℂ) :
    ‖a + d‖ ^ 2 = ‖a‖ ^ 2 + 2 * (star a * d).re + ‖d‖ ^ 2 := by
  have h1 : ‖a + d‖ ^ 2 = Complex.normSq (a + d) := by
    rw [Complex.normSq_eq_norm_sq]
  have h2 : Complex.normSq (a + d) =
      Complex.normSq a + Complex.normSq d + 2 * (star a * d).re := by
    have hre : (star a * d).re = a.re * d.re + a.im * d.im := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, hre]
    ring
  rw [h1, h2, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  ring

theorem lemma_4_4 (n : ℕ) (ψ σ₀ σprev : Bits n → ℂ) (hψ : IsUnitVec ψ) (hσ₀ : IsUnitVec σ₀)
    (hσ : IsUnitVec σprev) (h0 : 1 / 2 ≤ ‖braket ψ σ₀‖ ^ 2) (D : Op n) :
    1 - ‖braket ψ (stageUpdate σ₀ σprev D)‖ ^ 2 ≤
        vnormSq (stageError ψ σ₀ σprev D) / ‖braket ψ σ₀‖ ^ 2 ∧
      vnormSq (stageError ψ σ₀ σprev D) / ‖braket ψ σ₀‖ ^ 2 ≤
        2 * vnormSq (stageError ψ σ₀ σprev D) := by
  set a : ℂ := braket ψ σ₀ with ha
  set e : Bits n → ℂ := stageError ψ σ₀ σprev D with he
  set t : Bits n → ℂ := stageTilde σ₀ σprev D with ht
  have hψt : braket ψ t = a + braket ψ e := braket_tilde ψ σ₀ σprev D hψ
  have ha0 : (0:ℝ) < ‖a‖ ^ 2 := lt_of_lt_of_le (by norm_num) h0
  have hE : 0 ≤ vnormSq e := vnormSq_nonneg e
  have hdiv_le : vnormSq e / ‖a‖ ^ 2 ≤ 2 * vnormSq e := by
    rw [div_le_iff₀ ha0]
    calc vnormSq e = 1 * vnormSq e := by ring
    _ ≤ (2 * ‖a‖ ^ 2) * vnormSq e := by
        apply mul_le_mul_of_nonneg_right _ hE
        nlinarith [h0]
    _ = 2 * vnormSq e * ‖a‖ ^ 2 := by ring
  refine ⟨?_, hdiv_le⟩
  by_cases htpos : 0 < vnormSq t
  · have hupd : stageUpdate σ₀ σprev D =
        (((Real.sqrt (vnormSq t))⁻¹ : ℝ) : ℂ) • t := by
      unfold stageUpdate
      rw [if_pos htpos]
    have hψupd : braket ψ (stageUpdate σ₀ σprev D) =
        (((Real.sqrt (vnormSq t))⁻¹ : ℝ) : ℂ) * (a + braket ψ e) := by
      rw [hupd, braket_smul_right, hψt]
    rw [hψupd, norm_mul]
    have hc : ‖(((Real.sqrt (vnormSq t))⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt (vnormSq t))⁻¹ := by
      simp [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    rw [hc, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt htpos)]
    set d : ℂ := braket ψ e with hd
    have hψψ : braket ψ ψ = (1 : ℂ) := by rw [braket_self_eq, hψ]; simp
    set w : Bits n → ℂ := e - d • ψ with hwdef
    have hw0 : braket ψ w = 0 := by
      rw [hwdef, braket_sub_right, braket_smul_right, hψψ, mul_one, sub_self]
    have htw : t = (a + d) • ψ + w := by
      have h1 : t = braket σprev σ₀ • σprev + D.mulVec σ₀ := by
        rw [ht, stageTilde_apply]
      have h2 : e = D.mulVec σ₀ - (a • ψ - braket σprev σ₀ • σprev) := by
        rw [he, stageError_apply]
      funext z
      have hz1 := congrFun h1 z
      have hz2 := congrFun h2 z
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hz1 hz2 ⊢
      rw [hwdef] at *
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
      linear_combination hz1 - hz2
    have hY : vnormSq t = ‖a + d‖ ^ 2 + vnormSq w := by
      rw [htw]; exact braket_self_smul_add ψ w hψ hw0 (a + d)
    have hW : vnormSq w = vnormSq e - ‖d‖ ^ 2 := vnormSq_sub_smul_braket ψ hψ e
    -- abbreviations for real inequality
    set A : ℝ := ‖a‖ ^ 2 with hA
    set E : ℝ := vnormSq e with hEdef
    set Dd : ℝ := ‖d‖ ^ 2 with hDd
    set R : ℝ := (star a * d).re with hR
    have hY2 : ‖a + d‖ ^ 2 = A + 2 * R + Dd := normSq_add_real a d
    have hEpos : 0 ≤ E := vnormSq_nonneg e
    have hDdE : Dd ≤ E := by
      have hh := norm_braket_sq_le ψ e
      rwa [hψ, one_mul] at hh
    have hRbound : -‖a‖ * ‖d‖ ≤ R := by
      have hle : -(‖star a * d‖) ≤ (star a * d).re := by
        have h2 := Complex.abs_re_le_norm (star a * d)
        have h3 : |(star a * d).re| ≤ ‖star a * d‖ := h2
        linarith [neg_abs_le ((star a * d).re)]
      have hnorm : ‖star a * d‖ = ‖a‖ * ‖d‖ := by simp [norm_mul]
      rw [hnorm] at hle
      rw [hR]; linarith [hle]
    have hYpos : (0:ℝ) < ‖a + d‖ ^ 2 + vnormSq w := by
      rw [← hY]; exact htpos
    have hden : (0:ℝ) < A + 2 * R + E := by
      have h1 : A + 2 * R + E = ‖a + d‖ ^ 2 + vnormSq w := by
        rw [hY2, hW]; ring
      rw [h1]; exact hYpos
    have hmain : (1:ℝ) - ‖a + d‖ ^ 2 * (‖a + d‖ ^ 2 + vnormSq w)⁻¹ ≤ E / A := by
      have h1 : (1:ℝ) - ‖a + d‖ ^ 2 * (‖a + d‖ ^ 2 + vnormSq w)⁻¹
          = vnormSq w / (‖a + d‖ ^ 2 + vnormSq w) := by
        field_simp
        ring
      rw [h1, div_le_div_iff₀ hYpos ha0]
      rw [hY2, hW]
      have hsq : (0:ℝ) ≤ (E - ‖a‖ * ‖d‖) ^ 2 := sq_nonneg _
      have hnorma : ‖a‖ ^ 2 = A := rfl
      have hnormd : ‖d‖ ^ 2 = Dd := rfl
      nlinarith [hRbound, hsq, hEpos, hDdE, ha0, sq_nonneg ‖a‖, sq_nonneg ‖d‖,
        mul_nonneg (norm_nonneg a) (norm_nonneg d)]
    rw [← hY] at hmain
    -- hmain : 1 - ‖a+d‖^2 * (vnormSq t)⁻¹ ≤ E/A ; goal commuted
    have : (vnormSq t)⁻¹ * ‖a + d‖ ^ 2 = ‖a + d‖ ^ 2 * (vnormSq t)⁻¹ := by ring
    rw [this]
    exact hmain
  · have ht0 : vnormSq t = 0 := le_antisymm (not_lt.1 htpos) (vnormSq_nonneg t)
    have hupd : stageUpdate σ₀ σprev D = σprev := by
      unfold stageUpdate
      rw [if_neg htpos]
    have ht_eq : t = 0 := (vnormSq_eq_zero_iff t).1 ht0
    have hψt0 : a + braket ψ e = 0 := by
      rw [← hψt, ht_eq]; simp [braket]
    have hae : ‖a‖ ^ 2 = ‖braket ψ e‖ ^ 2 := by
      have : braket ψ e = -a := by rw [add_comm] at hψt0; exact eq_neg_of_add_eq_zero_left hψt0
      rw [this, norm_neg]
    rw [hupd]
    have hCS : ‖braket ψ e‖ ^ 2 ≤ vnormSq e := by
      have := norm_braket_sq_le ψ e
      rwa [hψ, one_mul] at this
    have he_eq : e = (-a) • ψ := by
      have ht0' : stageTilde σ₀ σprev D = 0 := ht_eq
      rw [stageTilde_apply] at ht0'
      have hD : D.mulVec σ₀ = -(braket σprev σ₀ • σprev) :=
        eq_neg_of_add_eq_zero_right ht0'
      rw [he, stageError_apply, hD]
      funext z
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hEe : vnormSq e = ‖a‖ ^ 2 := by
      rw [he_eq, vnormSq_smul, hψ]
      simp
    rw [hEe]
    have hle1 : ‖braket ψ σprev‖ ^ 2 ≤ 1 := by
      have hh := norm_braket_sq_le ψ σprev
      rwa [hψ, hσ, mul_one] at hh
    rw [div_self (ne_of_gt ha0)]
    linarith [sq_nonneg ‖braket ψ σprev‖]

end ShadowBootstrap

theorem solution (n : ℕ) (ψ σ₀ σprev : ClassicalShadow.Linear.Bits n → ℂ)
    (hψ : ShadowBootstrap.IsUnitVec ψ) (hσ₀ : ShadowBootstrap.IsUnitVec σ₀)
    (hσ : ShadowBootstrap.IsUnitVec σprev)
    (h0 : 1 / 2 ≤ ‖ShadowBootstrap.braket ψ σ₀‖ ^ 2) (D : ClassicalShadow.Linear.Op n) :
    1 - ‖ShadowBootstrap.braket ψ (ShadowBootstrap.stageUpdate σ₀ σprev D)‖ ^ 2 ≤
        ShadowBootstrap.vnormSq (ShadowBootstrap.stageError ψ σ₀ σprev D) /
          ‖ShadowBootstrap.braket ψ σ₀‖ ^ 2 ∧
      ShadowBootstrap.vnormSq (ShadowBootstrap.stageError ψ σ₀ σprev D) /
          ‖ShadowBootstrap.braket ψ σ₀‖ ^ 2 ≤
        2 * ShadowBootstrap.vnormSq (ShadowBootstrap.stageError ψ σ₀ σprev D) :=
  ShadowBootstrap.lemma_4_4 n ψ σ₀ σprev hψ hσ₀ hσ h0 D
