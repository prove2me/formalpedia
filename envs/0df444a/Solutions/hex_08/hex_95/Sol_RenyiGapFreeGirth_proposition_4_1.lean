-- Prove2me | solution 1 for RenyiGapFreeGirth.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:13:52.670111+00:00
-- url     : https://prove2.me/submissions/90641109-0939-4139-ad68-5a7c956616a9

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel
import Theorems.hex_74.hex_ea.Thm_RenyiGapFreeGirth_remark_4_2

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P41

lemma jensen_log {ι : Type*} [Fintype ι] (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hy : ∀ i, w i ≠ 0 → 0 < y i) :
    ∑ i, w i * Real.log (y i) ≤ Real.log (∑ i, w i * y i) := by
  set T := ∑ i, w i * y i with hTdef
  have hnn : ∀ j, 0 ≤ w j * y j := by
    intro j
    rcases eq_or_ne (w j) 0 with h | h
    · simp [h]
    · exact (mul_pos (lt_of_le_of_ne (hw j) (Ne.symm h)) (hy j h)).le
  have hT : 0 < T := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hw1
    have : 0 < w i * y i := mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi)) (hy i hi)
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  have key : ∀ i, w i * Real.log (y i) - w i * Real.log T ≤ w i * (y i / T - 1) := by
    intro i
    rcases eq_or_ne (w i) 0 with h | h
    · simp [h]
    · rw [← mul_sub, ← Real.log_div (hy i h).ne' hT.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hy i h) hT)) (hw i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul] at hsum
  have h0 : ∑ i, w i * (y i / T - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    rw [show ∑ i, w i * (y i / T) = (∑ i, w i * y i) / T by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)]
    rw [← hTdef, div_self hT.ne']; ring
  linarith

lemma renyi_ge_collision {ι : Type*} [Fintype ι] (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hl1 : ∑ i, l i = 1) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    -Real.log (∑ i, l i ^ 2) ≤ renyiVec (p : WithTop ℝ) l := by
  obtain ⟨i0, hi0⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hl1
  have hi0' : 0 < l i0 := lt_of_le_of_ne (hl i0) (Ne.symm hi0)
  have hS : 0 < ∑ i, l i ^ 2 :=
    lt_of_lt_of_le (by positivity : 0 < l i0 ^ 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i0))
  have hH1 : ∑ i, l i * Real.log (l i) ≤ Real.log (∑ i, l i ^ 2) := by
    have := jensen_log l l hl hl1 (fun i hi => lt_of_le_of_ne (hl i) (Ne.symm hi))
    simpa [sq] using this
  have hSp : 0 < ∑ i, l i ^ p :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hi0' p)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hl j) p) (Finset.mem_univ i0))
  have hmulrpow : ∀ i, l i * l i ^ (p - 1) = l i ^ p := by
    intro i
    rcases eq_or_lt_of_le (hl i) with h | h
    · rw [← h]; simp [Real.zero_rpow hp0.ne']
    · conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add h, Real.rpow_one]
  show _ ≤ (if p = 1 then ∑ i, Real.negMulLog (l i) else (1 - p)⁻¹ * Real.log (∑ i, l i ^ p))
  split_ifs with h1
  · have : ∑ i, Real.negMulLog (l i) = -∑ i, l i * Real.log (l i) := by
      simp [Real.negMulLog, Finset.sum_neg_distrib]
    rw [this]; linarith
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · -- 0 < p < 1
      have hJ := jensen_log l (fun i => l i ^ (p - 1)) hl hl1
        (fun i hi => Real.rpow_pos_of_pos (lt_of_le_of_ne (hl i) (Ne.symm hi)) _)
      have e1 : ∑ i, l i * Real.log (l i ^ (p - 1)) = (p - 1) * ∑ i, l i * Real.log (l i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rcases eq_or_lt_of_le (hl i) with h | h
        · rw [← h]; simp
        · rw [Real.log_rpow h]; ring
      have e2 : ∑ i, l i * l i ^ (p - 1) = ∑ i, l i ^ p :=
        Finset.sum_congr rfl (fun i _ => hmulrpow i)

      rw [e1, e2] at hJ
      have h1p : 0 < 1 - p := by linarith
      have hm := mul_le_mul_of_nonpos_left hH1 (by linarith : p - 1 ≤ 0)
      rw [inv_mul_eq_div, le_div_iff₀ h1p]
      nlinarith
    · -- 1 < p ≤ 2
      set S := ∑ i, l i ^ 2 with hSdef
      have hkey : ∑ i, l i ^ p ≤ S ^ (p - 1) := by
        have hterm : ∀ i, l i ^ p / S ^ (p - 1) ≤ (p - 1) * (l i ^ 2 / S) + (2 - p) * l i := by
          intro i
          have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p - 1) (w₂ := 2 - p)
            (p₁ := l i / S) (p₂ := 1) (by linarith) (by linarith) (div_nonneg (hl i) hS.le)
            zero_le_one (by ring)
          rw [Real.one_rpow, mul_one, mul_one] at hamgm
          have := mul_le_mul_of_nonneg_left hamgm (hl i)
          rw [Real.div_rpow (hl i) hS.le, ← mul_div_assoc, hmulrpow i] at this
          calc l i ^ p / S ^ (p - 1) ≤ l i * ((p - 1) * (l i / S) + (2 - p)) := this
            _ = (p - 1) * (l i ^ 2 / S) + (2 - p) * l i := by ring
        have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← hSdef, div_self hS.ne', hl1] at hsum
        have hSp1 : 0 < S ^ (p - 1) := Real.rpow_pos_of_pos hS _
        rw [div_le_iff₀ hSp1] at hsum
        linarith
      have hlog : Real.log (∑ i, l i ^ p) ≤ (p - 1) * Real.log S := by
        rw [← Real.log_rpow hS]
        exact Real.log_le_log hSp hkey
      have hp1 : 1 - p < 0 := by linarith
      have hinv : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr hp1
      calc -Real.log S = (1 - p)⁻¹ * ((p - 1) * Real.log S) := by
            field_simp; ring
        _ ≤ (1 - p)⁻¹ * Real.log (∑ i, l i ^ p) := mul_le_mul_of_nonpos_left hlog hinv.le



section Mat
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- squared Euclidean norm -/
noncomputable def nsq (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nsq_nonneg (v : n → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg (fun i _ => by positivity)

lemma star_dot_self (v : n → ℂ) : star v ⬝ᵥ v = ((nsq v : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, nsq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.conj_mul']
  rfl

lemma cs (a b : n → ℂ) : ‖star a ⬝ᵥ b‖ ≤ Real.sqrt (nsq a) * Real.sqrt (nsq b) := by
  calc ‖star a ⬝ᵥ b‖ = ‖∑ i, star (a i) * b i‖ := rfl
    _ ≤ ∑ i, ‖star (a i) * b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖b i‖ := by simp
    _ ≤ Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma rayleigh (M : Matrix n n ℂ) (v : n → ℂ) :
    nsq (M *ᵥ v) ≤ (⨆ j, sqSing M j) * nsq v := by
  set hP := isHermitian_conjTranspose_mul_self M
  set e := hP.eigenvalues with he
  have hsq : sqSing M = e := rfl
  set U : Matrix n n ℂ := (hP.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hspec : Mᴴ * M = U * diagonal (RCLike.ofReal ∘ e) * star U := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  set w := star U *ᵥ v with hw
  have hsw : star v ᵥ* U = star w := by
    rw [hw, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have h1 : ((nsq (M *ᵥ v) : ℝ) : ℂ) = ((∑ j, e j * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hspec,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hsw, ← hw]
    simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Complex.conj_mul']
    simp only [RCLike.star_def, RCLike.ofReal_eq_complex_ofReal]
    ring
  have h2 : ((nsq w : ℝ) : ℂ) = ((nsq v : ℝ) : ℂ) := by
    rw [← star_dot_self, ← star_dot_self, ← hsw, hw, ← dotProduct_mulVec, mulVec_mulVec, hUU',
      one_mulVec]
  have h1' : nsq (M *ᵥ v) = ∑ j, e j * ‖w j‖ ^ 2 := by exact_mod_cast h1
  have h2' : nsq w = nsq v := by exact_mod_cast h2
  rw [h1', ← h2', hsq, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  exact mul_le_mul_of_nonneg_right (le_ciSup (Set.finite_range _).bddAbove j) (by positivity)

lemma sqSing_sup_nonneg (M : Matrix n n ℂ) : 0 ≤ ⨆ j, sqSing M j :=
  Real.iSup_nonneg (fun j => eigenvalues_conjTranspose_mul_self_nonneg M j)

lemma trace_mul_le_opNorm (M X : Matrix n n ℂ) (hX : IsState X) :
    ‖(M * X).trace‖ ≤ opNorm M := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.1
  set E := ⨆ j, sqSing M j with hEdef
  have hE : 0 ≤ E := sqSing_sup_nonneg M
  have htrX : ∑ k, nsq (v k) = 1 := by
    have h := hX.2
    rw [hv, trace_sum] at h
    simp only [trace_vecMulVec] at h
    have h' : ∑ k, ((nsq (v k) : ℝ) : ℂ) = 1 := by
      rw [← h]; refine Finset.sum_congr rfl (fun k _ => ?_); rw [dotProduct_comm, star_dot_self]
    exact_mod_cast h'
  have htr : (M * X).trace = ∑ k, star (v k) ⬝ᵥ (M *ᵥ v k) := by
    rw [hv, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [htr]
  calc ‖∑ k, star (v k) ⬝ᵥ (M *ᵥ v k)‖ ≤ ∑ k, ‖star (v k) ⬝ᵥ (M *ᵥ v k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, Real.sqrt (nsq (v k)) * (Real.sqrt E * Real.sqrt (nsq (v k))) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        refine (cs _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_mul hE]
        exact Real.sqrt_le_sqrt (rayleigh M (v k))
    _ = Real.sqrt E * ∑ k, nsq (v k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
        have h := Real.mul_self_sqrt (nsq_nonneg (v k))
        calc Real.sqrt (nsq (v k)) * (Real.sqrt E * Real.sqrt (nsq (v k)))
            = Real.sqrt E * (Real.sqrt (nsq (v k)) * Real.sqrt (nsq (v k))) := by ring
          _ = Real.sqrt E * nsq (v k) := by rw [h]
    _ = opNorm M := by rw [htrX, mul_one]; rfl

lemma sum_sq_eig {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = ((A * A).trace).re := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAA : A * A = U * (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * star U := by
    conv_lhs => rw [hspec]
    calc U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U *
          (U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U)
        = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U * U) *
            diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hAA, trace_mul_cycle, hUU, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal,
    Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [sq]

end Mat


lemma sum_sq_pos {ι : Type*} [Fintype ι] (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hl1 : ∑ i, l i = 1) : 0 < ∑ i, l i ^ 2 := by
  obtain ⟨i0, hi0⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hl1
  have hi0' : 0 < l i0 := lt_of_le_of_ne (hl i0) (Ne.symm hi0)
  exact lt_of_lt_of_le (by positivity : 0 < l i0 ^ 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i0))

section Chan
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma toC_conjTranspose (A : Matrix ι ι ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext i j; simp [toC, conjTranspose_apply, transpose_apply]

lemma toC_mul (A B : Matrix ι ι ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma toC_one : toC (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

lemma toC_sub (A B : Matrix ι ι ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

lemma toC_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : (toC A).PosSemidef := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have : toC A = ∑ k, vecMulVec (fun i => ((v k i : ℝ) : ℂ))
      (star (fun i => ((v k i : ℝ) : ℂ))) := by
    rw [hv]; ext i j
    simp [toC, vecMulVec_apply, Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ (fun k _ => posSemidef_vecMulVec_self_star _)

lemma one_sub_sq_posSemidef (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef)
    (hF1 : (1 - F).PosSemidef) : (1 - F * F).PosSemidef := by
  have hFh : Fᴴ = F := by rw [conjTranspose_eq_transpose_of_trivial, hFs]
  have h1h : (1 - F)ᴴ = 1 - F := by rw [conjTranspose_sub, conjTranspose_one, hFh]
  have h1 : ((1 - F)ᴴ * F * (1 - F)).PosSemidef := hF0.conjTranspose_mul_mul_same (1 - F)
  have h2 : (Fᴴ * (1 - F) * F).PosSemidef := hF1.conjTranspose_mul_mul_same F
  rw [hFh] at h2; rw [h1h] at h1
  have : 1 - F * F = (1 - F) + ((1 - F) * F * (1 - F) + F * (1 - F) * F) := by noncomm_ring
  rw [this]
  exact hF1.add (h1.add h2)

variable (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ)

lemma chan_apply (X : Matrix ι ι ℂ) (s t : κ) :
    chanForm W F X s t = ((Fintype.card κ : ℂ))⁻¹ *
        (toC (W s) * toC F * X * toC F * (toC (W t))ᴴ).trace
      + if s = t then ((Fintype.card κ : ℂ))⁻¹ * ((1 - toC F * toC F) * X).trace else 0 := rfl

lemma chan_diag (hW : ∀ s, (W s)ᵀ * W s = 1) (X : Matrix ι ι ℂ) (hX : X.trace = 1) (s : κ) :
    chanForm W F X s s = ((Fintype.card κ : ℂ))⁻¹ := by
  have hWW : ∀ Y : Matrix ι ι ℂ, (toC (W s))ᴴ * (toC (W s) * Y) = Y := by
    intro Y; rw [← Matrix.mul_assoc, toC_conjTranspose, ← toC_mul, hW s, toC_one, Matrix.one_mul]
  rw [chan_apply, if_pos rfl]
  have e1 : (toC (W s) * toC F * X * toC F * (toC (W s))ᴴ).trace = (toC F * toC F * X).trace := by
    rw [trace_mul_comm (toC (W s) * toC F * X * toC F)]
    have : (toC (W s))ᴴ * (toC (W s) * toC F * X * toC F) = toC F * X * toC F := by
      simp only [Matrix.mul_assoc]; rw [hWW]
    rw [this, trace_mul_comm (toC F * X) (toC F), ← Matrix.mul_assoc]
  rw [e1, sub_mul, trace_sub, Matrix.one_mul, hX]
  ring

lemma chan_offdiag (X : Matrix ι ι ℂ) {s t : κ} (hst : s ≠ t) :
    chanForm W F X s t = ((Fintype.card κ : ℂ))⁻¹ *
      (toC F * (toC (W t))ᴴ * toC (W s) * toC F * X).trace := by
  have e : (toC (W s) * toC F * X * toC F * (toC (W t))ᴴ).trace =
      (toC F * (toC (W t))ᴴ * toC (W s) * toC F * X).trace := by
    rw [show toC (W s) * toC F * X * toC F * (toC (W t))ᴴ =
        (toC (W s) * toC F * X) * (toC F * (toC (W t))ᴴ) by simp only [Matrix.mul_assoc]]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [chan_apply, if_neg hst, add_zero, e]

lemma chan_trace [Nonempty κ] (hW : ∀ s, (W s)ᵀ * W s = 1) (X : Matrix ι ι ℂ)
    (hX : X.trace = 1) : (chanForm W F X).trace = 1 := by
  simp only [trace, diag, chan_diag W F hW X hX, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma chan_posSemidef (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (X : Matrix ι ι ℂ) (hX : X.PosSemidef) : (chanForm W F X).PosSemidef := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hFh : (toC F)ᴴ = toC F := by rw [toC_conjTranspose, hFs]
  have hG : (1 - toC F * toC F).PosSemidef := by
    have := toC_posSemidef (one_sub_sq_posSemidef F hFs hF0 hF1)
    rwa [toC_sub, toC_one, toC_mul] at this
  let z : Fin m → ι → κ → ℂ := fun k i s => ((toC (W s) * toC F) *ᵥ v k) i
  let N : Matrix κ κ ℂ := ∑ k, ∑ i, vecMulVec (z k i) (star (z k i))
  have hNpsd : N.PosSemidef :=
    posSemidef_sum _ (fun k _ => posSemidef_sum _ (fun i _ => posSemidef_vecMulVec_self_star _))
  have hc0 : 0 ≤ ((1 - toC F * toC F) * X).trace := by
    rw [hv, Finset.mul_sum, trace_sum]
    refine Finset.sum_nonneg (fun k _ => ?_)
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact hG.dotProduct_mulVec_nonneg (v k)
  have hNst : ∀ s t, (toC (W s) * toC F * X * toC F * (toC (W t))ᴴ).trace = N s t := by
    intro s t
    rw [hv]
    simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, N, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, trace_vecMulVec,
      vecMul_vecMul]
    have : star (v k) ᵥ* (toC F * (toC (W t))ᴴ) = star ((toC (W t) * toC F) *ᵥ v k) := by
      rw [star_mulVec, conjTranspose_mul, hFh]
    rw [this]
    simp only [dotProduct, vecMulVec_apply, z, Pi.star_apply]
  have hD : (0 : ℂ) ≤ ((Fintype.card κ : ℂ))⁻¹ := by
    have : ((Fintype.card κ : ℂ))⁻¹ = (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [this]; exact Complex.zero_le_real.mpr (by positivity)
  have hform : chanForm W F X = ((Fintype.card κ : ℂ))⁻¹ • N +
      (((Fintype.card κ : ℂ))⁻¹ * ((1 - toC F * toC F) * X).trace) • (1 : Matrix κ κ ℂ) := by
    ext s t
    rw [chan_apply, hNst s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  rw [hform]
  exact (hNpsd.smul hD).add (PosSemidef.one.smul (mul_nonneg hD hc0))

lemma trace_testT [Nonempty κ] (X : Matrix ι ι ℂ) (Δ : Matrix κ κ ℂ)
    (hoff : ∀ s t, s ≠ t → Δ s t = chanForm W F X s t) :
    (toC F * testT W Δ * toC F * X).trace =
      (Fintype.card κ : ℂ) * ∑ s, ∑ t, if s ≠ t then Δ s t * Δ t s else 0 := by
  have hD : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [testT, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  refine Finset.sum_congr rfl (fun t _ => ?_)
  split_ifs with hst
  · rw [hoff t s (Ne.symm hst), chan_offdiag W F X (Ne.symm hst)]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    have e : (toC F * ((toC (W s))ᴴ * toC (W t)) * toC F * X).trace =
        (toC F * (toC (W s))ᴴ * toC (W t) * toC F * X).trace := by
      simp only [Matrix.mul_assoc]
    rw [e]
    field_simp
  · simp

lemma sum_offdiag_eq (Δ : Matrix κ κ ℂ) (hh : Δ.IsHermitian) (hd : ∀ s, Δ s s = 0) :
    (∑ s, ∑ t, if s ≠ t then Δ s t * Δ t s else 0) = (((hsNorm Δ) ^ 2 : ℝ) : ℂ) := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg (fun s _ => Finset.sum_nonneg
    (fun t _ => by positivity)))]
  push_cast
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
  have hts : Δ t s = star (Δ s t) := by
    have := congrFun (congrFun hh t) s
    rw [conjTranspose_apply] at this
    exact this.symm
  split_ifs with hst
  · rw [hts, RCLike.star_def, Complex.mul_conj']
  · push Not at hst; subst hst; simp [hd]

lemma trace_mul_self_herm (A : Matrix κ κ ℂ) (hA : A.IsHermitian) :
    ((A * A).trace).re = ∑ s, ∑ t, ‖A s t‖ ^ 2 := by
  have : (A * A).trace = ∑ s, ∑ t, (((‖A s t‖ ^ 2 : ℝ)) : ℂ) := by
    simp only [trace, diag, mul_apply]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    have hts : A t s = star (A s t) := by
      have := congrFun (congrFun hA t) s
      rw [conjTranspose_apply] at this
      exact this.symm
    rw [hts, RCLike.star_def, Complex.mul_conj']
    push_cast; ring
  rw [this, Complex.re_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun t _ => Complex.ofReal_re _)

end Chan

section New
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma nsq_eigenvector {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    nsq (⇑(hA.eigenvectorBasis i)) = 1 := by
  have h := hA.eigenvectorBasis.orthonormal.1 i
  rw [EuclideanSpace.norm_eq] at h
  have h2 : Real.sqrt (nsq (⇑(hA.eigenvectorBasis i))) = 1 := h
  have h0 := nsq_nonneg (⇑(hA.eigenvectorBasis i))
  rw [Real.sqrt_eq_one] at h2
  exact h2

/-- Eigenvalues are bounded by a bound on the quadratic form. -/
lemma eig_le (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℝ)
    (h : ∀ z : n → ℂ, RCLike.re (star z ⬝ᵥ (A *ᵥ z)) ≤ c * nsq z) (i : n) :
    hA.eigenvalues i ≤ c := by
  rw [hA.eigenvalues_eq]
  have := h (⇑(hA.eigenvectorBasis i))
  rwa [nsq_eigenvector hA i, mul_one] at this

/-- For Hermitian `A` with `|λᵢ| ≤ c`, `‖A v‖² ≤ c² ‖v‖²`. -/
lemma herm_nsq_le (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℝ)
    (hc : ∀ i, |hA.eigenvalues i| ≤ c) (v : n → ℂ) :
    nsq (A *ᵥ v) ≤ c ^ 2 * nsq v := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUnsq : ∀ x, nsq (U *ᵥ x) = nsq x := by
    intro x
    have : ((nsq (U *ᵥ x) : ℝ) : ℂ) = ((nsq x : ℝ) : ℂ) := by
      rw [← star_dot_self, ← star_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        ← star_eq_conjTranspose, hUU, one_mulVec]
    exact_mod_cast this
  have hU'nsq : ∀ x, nsq (star U *ᵥ x) = nsq x := by
    intro x
    have : ((nsq (star U *ᵥ x) : ℝ) : ℂ) = ((nsq x : ℝ) : ℂ) := by
      rw [← star_dot_self, ← star_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        ← star_eq_conjTranspose, star_star, hUU', one_mulVec]
    exact_mod_cast this
  set w := star U *ᵥ v with hw
  have hAv : A *ᵥ v = U *ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ w) := by
    rw [hw, mulVec_mulVec, mulVec_mulVec, ← hspec]
  rw [hAv, hUnsq, ← hU'nsq v, ← hw]
  simp only [nsq, mulVec_diagonal, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_mul, mul_pow]
  have h1 : ‖(RCLike.ofReal (hA.eigenvalues i) : ℂ)‖ ^ 2 ≤ c ^ 2 := by
    rw [RCLike.norm_ofReal, sq_abs]
    have := hc i
    have h0 : 0 ≤ c := (abs_nonneg _).trans this
    nlinarith [abs_nonneg (hA.eigenvalues i), sq_abs (hA.eigenvalues i)]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The operator norm of a Hermitian matrix with eigenvalues in `[-c, c]` is at most `c`. -/
lemma opNorm_le_of_eig [Nonempty n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i, |hA.eigenvalues i| ≤ c) : opNorm A ≤ c := by
  unfold opNorm
  rw [← Real.sqrt_sq hc0]
  apply Real.sqrt_le_sqrt
  apply ciSup_le
  intro j
  set hP := isHermitian_conjTranspose_mul_self A
  show hP.eigenvalues j ≤ c ^ 2
  rw [hP.eigenvalues_eq]
  set u := ⇑(hP.eigenvectorBasis j)
  have e : star u ⬝ᵥ ((Aᴴ * A) *ᵥ u) = ((nsq (A *ᵥ u) : ℝ) : ℂ) := by
    rw [← star_dot_self, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  rw [e, RCLike.re_to_complex, Complex.ofReal_re]
  have := herm_nsq_le A hA c hc u
  rwa [nsq_eigenvector hP j, mul_one] at this

/-- `Tr(N X) ≥ 0` for positive semidefinite `N` and `X`. -/
lemma trace_mul_psd_nonneg {N X : Matrix n n ℂ} (hN : N.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (N * X).trace := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [hv, Finset.mul_sum, trace_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact hN.dotProduct_mulVec_nonneg (v k)

end New

/-- Rényi bound for `p > 2` from the purity and peak bounds. -/
lemma renyi_gt2 {ι : Type*} [Fintype ι] (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (c S : ℝ) (hc : ∀ i, l i ≤ c) (hS : ∑ i, l i ^ 2 ≤ S) (p : ℝ) (hp : 2 < p) :
    -(Real.log S + (p - 2) * Real.log c) / (p - 1) ≤ renyiVec (p : WithTop ℝ) l := by
  obtain ⟨i0, hi0⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at hl1
  have hi0' : 0 < l i0 := lt_of_le_of_ne (hl i0) (Ne.symm hi0)
  have hcpos : 0 < c := lt_of_lt_of_le hi0' (hc i0)
  have hS2 : 0 < ∑ i, l i ^ 2 := sum_sq_pos l hl hl1
  have hSpos : 0 < S := lt_of_lt_of_le hS2 hS
  have hSp : 0 < ∑ i, l i ^ p :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hi0' p)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hl j) p) (Finset.mem_univ i0))
  have hterm : ∀ i, l i ^ p ≤ c ^ (p - 2) * l i ^ 2 := by
    intro i
    rcases eq_or_lt_of_le (hl i) with h | h
    · rw [← h, Real.zero_rpow (by linarith)]; simp
    · have e : l i ^ p = l i ^ (p - 2) * l i ^ (2 : ℝ) := by
        rw [← Real.rpow_add h]; congr 1; ring
      rw [e, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hl i) (hc i) (by linarith))
        (by positivity)
  have hsum : ∑ i, l i ^ p ≤ c ^ (p - 2) * S := by
    calc ∑ i, l i ^ p ≤ ∑ i, c ^ (p - 2) * l i ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = c ^ (p - 2) * ∑ i, l i ^ 2 := by rw [Finset.mul_sum]
      _ ≤ c ^ (p - 2) * S := mul_le_mul_of_nonneg_left hS (by positivity)
  have hlog : Real.log (∑ i, l i ^ p) ≤ (p - 2) * Real.log c + Real.log S := by
    have := Real.log_le_log hSp hsum
    rwa [Real.log_mul (by positivity) hSpos.ne', Real.log_rpow hcpos] at this
  have hp1 : (p : WithTop ℝ) ≠ ((1 : ℝ) : WithTop ℝ) := by
    intro h; have := WithTop.coe_injective h; linarith
  show _ ≤ (if p = 1 then ∑ i, Real.negMulLog (l i) else (1 - p)⁻¹ * Real.log (∑ i, l i ^ p))
  rw [if_neg (by linarith : p ≠ 1)]
  have hneg : 1 - p < 0 := by linarith
  rw [show -(Real.log S + (p - 2) * Real.log c) / (p - 1) =
      (1 - p)⁻¹ * ((p - 2) * Real.log c + Real.log S) by
    rw [show (1 - p) = -(p - 1) by ring, inv_neg, div_eq_mul_inv]
    ring]
  exact mul_le_mul_of_nonpos_left hlog (inv_lt_zero.mpr hneg).le

/-- Rényi bound at `p = ∞` from the peak bound. -/
lemma renyi_top {ι : Type*} [Fintype ι] [Nonempty ι] (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hl1 : ∑ i, l i = 1) (c : ℝ) (hc : ∀ i, l i ≤ c) :
    -Real.log c ≤ renyiVec ⊤ l := by
  obtain ⟨i0, hi0⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at hl1
  have hi0' : 0 < l i0 := lt_of_le_of_ne (hl i0) (Ne.symm hi0)
  have hsup_pos : 0 < ⨆ i, l i :=
    lt_of_lt_of_le hi0' (le_ciSup (Set.finite_range _).bddAbove i0)
  have hsup_le : (⨆ i, l i) ≤ c := ciSup_le hc
  show -Real.log c ≤ -Real.log (⨆ i, l i)
  exact neg_le_neg (Real.log_le_log hsup_pos hsup_le)

section Quad
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma testL_conjTranspose (W : κ → Matrix ι ι ℝ) (z : κ → ℂ) :
    (testL W (star z))ᴴ = ∑ t, z t • (toC (W t))ᴴ := by
  simp [testL, conjTranspose_sum, conjTranspose_smul]

/-- The quadratic form of `Φ_F(X)`. -/
lemma chan_quad (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (X : Matrix ι ι ℂ) (z : κ → ℂ) :
    star z ⬝ᵥ (chanForm W F X *ᵥ z) =
      ((Fintype.card κ : ℂ))⁻¹ *
          (toC F * (testL W (star z))ᴴ * testL W (star z) * toC F * X).trace +
        ((Fintype.card κ : ℂ))⁻¹ * ((1 - toC F * toC F) * X).trace *
          ((nsq z : ℝ) : ℂ) := by
  rw [← star_dot_self]
  have hT : (toC F * (testL W (star z))ᴴ * testL W (star z) * toC F * X).trace =
      ∑ s, ∑ t, star (z s) * z t *
        (toC (W s) * toC F * X * toC F * (toC (W t))ᴴ).trace := by
    have hexp : toC F * (testL W (star z))ᴴ * testL W (star z) * toC F * X =
        ∑ t, ∑ s, (z t * star (z s)) • (toC F * (toC (W t))ᴴ * toC (W s) * toC F * X) := by
      rw [testL_conjTranspose]
      simp only [testL, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
      rw [mul_comm]
    rw [hexp]
    simp only [trace_sum, trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    have e : (toC F * (toC (W t))ᴴ * toC (W s) * toC F * X).trace =
        (toC (W s) * toC F * X * toC F * (toC (W t))ᴴ).trace := by
      rw [show toC F * (toC (W t))ᴴ * toC (W s) * toC F * X =
          (toC F * (toC (W t))ᴴ) * (toC (W s) * toC F * X) by simp only [Matrix.mul_assoc]]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e]
    ring
  rw [hT]
  simp only [dotProduct, mulVec, Pi.star_apply, chan_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    ring
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_eq_single s]
    · simp only [if_true]
      ring
    · intro t _ hts
      simp [Ne.symm hts]
    · intro h; exact absurd (Finset.mem_univ s) h

end Quad

end P41

open P41 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k γ r : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) (hr : 1 ≤ r)
    (π : G k γ r →* Matrix.orthogonalGroup ι ℝ)
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (h54 : Compress (brOf π) F C B) :
    let D : ℝ := Fintype.card (Br k γ r)
    let a0 : ℝ := 1 + C ^ 2 / D
    let b0 : ℝ := 1 + B
    let Φ := chanForm (brOf π) F
    (∀ X : Matrix ι ι ℂ, IsState X →
        hsNorm (Φ X - ((D : ℂ))⁻¹ • (1 : Matrix (Br k γ r) (Br k γ r) ℂ)) ≤ C / D ∧
        ((Φ X * Φ X).trace).re ≤ a0 / D ∧
        opNorm (Φ X) ≤ b0 / D) ∧
    (∀ p : ℝ, 0 < p → p ≤ 2 → Real.log D - Real.log a0 ≤ Hmin Φ (p : WithTop ℝ)) ∧
    (∀ p : ℝ, 2 < p →
        Real.log D - (Real.log a0 + (p - 2) * Real.log b0) / (p - 1) ≤ Hmin Φ (p : WithTop ℝ)) ∧
    Real.log D - Real.log b0 ≤ Hmin Φ ⊤ := by
  intro D a0 b0 Φ
  have : Nonempty (Fin γ) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hW : ∀ s, (brOf π s)ᵀ * brOf π s = 1 := fun s =>
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp (π (gs s)).2
  have hR := remark_4_2 k γ r hk hγ hr π F hFs hF0 hF1 C hC h54.1
  simp only [] at hR
  obtain ⟨hR1, hR2⟩ := hR
  have hDpos : (0 : ℝ) < D := by
    show (0 : ℝ) < (Fintype.card (Br k γ r) : ℝ)
    exact_mod_cast Fintype.card_pos
  have hb0 : 0 < b0 := by show 0 < 1 + B; linarith
  have ha0 : 0 < a0 := by show 0 < 1 + C ^ 2 / D; positivity
  -- the quadratic-form (peak) bound on every output state
  have hquad : ∀ X : Matrix ι ι ℂ, IsState X → ∀ z : Br k γ r → ℂ,
      RCLike.re (star z ⬝ᵥ (Φ X *ᵥ z)) ≤ b0 / D * nsq z := by
    intro X hX z
    have hFh : (toC F)ᴴ = toC F := by rw [toC_conjTranspose, hFs]
    rw [chan_quad]
    set L := testL (brOf π) (star z) with hL
    have hLoew := h54.2 (star z)
    have hnz : ∑ s, ‖(star z) s‖ ^ 2 = nsq z := by
      simp [nsq, Pi.star_apply, norm_star]
    rw [hnz] at hLoew
    -- `Tr(F L* L F X) ≤ B ‖z‖²`
    have h1 : RCLike.re ((toC F * Lᴴ * L * toC F * X).trace) ≤ B * nsq z := by
      have hpsd : (((B * nsq z : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
          toC F * Lᴴ * L * toC F).PosSemidef := hLoew
      have h0 := trace_mul_psd_nonneg hpsd hX.1
      rw [sub_mul, trace_sub, smul_mul, Matrix.one_mul, trace_smul, hX.2, smul_eq_mul,
        mul_one] at h0
      have h0' := (Complex.nonneg_iff.mp h0).1
      simp only [Complex.sub_re, Complex.ofReal_re] at h0'
      simp only [RCLike.re_to_complex]
      linarith
    -- `0 ≤ Tr((1 - F²) X) ≤ 1`
    have hG : (1 - toC F * toC F).PosSemidef := by
      have := toC_posSemidef (one_sub_sq_posSemidef F hFs hF0 hF1)
      rwa [toC_sub, toC_one, toC_mul] at this
    have hFF : (toC F * toC F).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self (toC F)
      rwa [hFh] at this
    have h2 : RCLike.re (((1 - toC F * toC F) * X).trace) ≤ 1 := by
      have h0 := trace_mul_psd_nonneg hFF hX.1
      rw [sub_mul, trace_sub, Matrix.one_mul, hX.2]
      have h0' := (Complex.nonneg_iff.mp h0).1
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.one_re]
      linarith
    have h2' : 0 ≤ RCLike.re (((1 - toC F * toC F) * X).trace) := by
      have h0 := trace_mul_psd_nonneg hG hX.1
      exact (Complex.nonneg_iff.mp h0).1
    have hDc : ((Fintype.card (Br k γ r) : ℂ))⁻¹ = ((D⁻¹ : ℝ) : ℂ) := by
      simp [D]
    rw [hDc]
    simp only [map_add, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
    simp only [RCLike.re_to_complex] at h1 h2 h2'
    have hD' : 0 < D⁻¹ := inv_pos.mpr hDpos
    have e1 := mul_le_mul_of_nonneg_left h1 hD'.le
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (nsq_nonneg z)) hD'.le
    have e3 : b0 / D * nsq z = D⁻¹ * (B * nsq z) + D⁻¹ * (1 * nsq z) := by
      show (1 + B) / D * nsq z = _
      field_simp
      ring
    rw [e3]
    nlinarith [e1, e2]
  -- the eigenvalues of every output state lie in `[0, b₀/D]`
  have heig : ∀ (X : Matrix ι ι ℂ) (hX : IsState X) (i : Br k γ r),
      |(chan_posSemidef (brOf π) F hFs hF0 hF1 X hX.1).isHermitian.eigenvalues i| ≤ b0 / D ∧
        0 ≤ (chan_posSemidef (brOf π) F hFs hF0 hF1 X hX.1).isHermitian.eigenvalues i ∧
        (chan_posSemidef (brOf π) F hFs hF0 hF1 X hX.1).isHermitian.eigenvalues i ≤ b0 / D := by
    intro X hX i
    have hpsd := chan_posSemidef (brOf π) F hFs hF0 hF1 X hX.1
    have hnn := hpsd.eigenvalues_nonneg i
    have hle := eig_le _ hpsd.isHermitian (b0 / D) (hquad X hX) i
    exact ⟨by rw [abs_of_nonneg hnn]; exact hle, hnn, hle⟩
  have hb0D : 0 < b0 / D := div_pos hb0 hDpos
  have ha0D : 0 < a0 / D := div_pos ha0 hDpos
  -- spectral data of an output state
  have hdata : ∀ X : Matrix ι ι ℂ, IsState X →
      (∀ i, 0 ≤ spec (Φ X) i) ∧ ∑ i, spec (Φ X) i = 1 ∧ ∑ i, spec (Φ X) i ^ 2 ≤ a0 / D ∧
        ∀ i, spec (Φ X) i ≤ b0 / D := by
    intro X hX
    have hpsd := chan_posSemidef (brOf π) F hFs hF0 hF1 X hX.1
    have hΦh := hpsd.isHermitian
    have hspec : spec (Φ X) = hΦh.eigenvalues := by
      show spec (chanForm (brOf π) F X) = _
      rw [spec, dif_pos hΦh]
    rw [hspec]
    refine ⟨hpsd.eigenvalues_nonneg, ?_, ?_, fun i => (heig X hX i).2.2⟩
    · have h := hΦh.trace_eq_sum_eigenvalues
      rw [chan_trace (brOf π) F hW X hX.2] at h
      have h2 := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.one_re, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re] at h2
      exact h2.symm
    · rw [sum_sq_eig hΦh]
      exact (hR1 X hX).2
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hne : ∀ q : WithTop ℝ, ((fun ρ => renyi q (Φ ρ)) '' {ρ | IsState ρ}).Nonempty := by
    intro q
    refine ⟨_, ⟨diagonal (Pi.single i0 1), ?_, rfl⟩⟩
    refine ⟨PosSemidef.diagonal ?_, ?_⟩
    · intro i; by_cases h : i = i0
      · subst h; simp
      · simp [h]
    · simp [trace_diagonal]
  refine ⟨fun X hX => ⟨(hR1 X hX).1, (hR1 X hX).2, ?_⟩, hR2, ?_, ?_⟩
  · have hpsd := chan_posSemidef (brOf π) F hFs hF0 hF1 X hX.1
    exact opNorm_le_of_eig _ hpsd.isHermitian (b0 / D) hb0D.le (fun i => (heig X hX i).1)
  · intro p hp
    refine le_csInf (hne _) ?_
    rintro y ⟨X, hX, rfl⟩
    obtain ⟨hnn, hs1, hs2, hsc⟩ := hdata X hX
    have := renyi_gt2 (spec (Φ X)) hnn hs1 (b0 / D) (a0 / D) hsc hs2 p hp
    show _ ≤ renyiVec (p : WithTop ℝ) (spec (Φ X))
    refine le_trans (le_of_eq ?_) this
    rw [Real.log_div ha0.ne' hDpos.ne', Real.log_div hb0.ne' hDpos.ne']
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  · refine le_csInf (hne _) ?_
    rintro y ⟨X, hX, rfl⟩
    obtain ⟨hnn, hs1, hs2, hsc⟩ := hdata X hX
    have := renyi_top (spec (Φ X)) hnn hs1 (b0 / D) hsc
    show _ ≤ renyiVec ⊤ (spec (Φ X))
    refine le_trans (le_of_eq ?_) this
    rw [Real.log_div hb0.ne' hDpos.ne']
    ring
