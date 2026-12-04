-- Prove2me | solution 1 for Arxiv2412_03183.gain_objective_nonconvex
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T19:50:17.684536+00:00
-- url     : https://prove2.me/submissions/e90b62ff-9fbf-4f3e-8afa-24ed4f237602

import Mathlib
import Definitions.hex_a9.hex_89.Def_Arxiv2412_03183_Basic

open Finset
open Arxiv2412_03183

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S] {N : S → ℕ} {M Nx Ny : ℕ}

private lemma stepWeight_pos (D : ObsSetup S N M Nx Ny) (p : GainIdx N) (h : 0 < p.2.val) :
    0 < stepWeight D p h := by
  unfold stepWeight predIdx
  apply one_div_pos.mpr
  have hlt : (⟨p.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩ : Fin (N p.1)) < p.2 := by
    change p.2.val - 1 < p.2.val
    omega
  have htime := D.time_lt p.1 ⟨p.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩ p.2 hlt
  linarith

private lemma gainReg_nonneg (D : ObsSetup S N M Nx Ny) {mu1 mu2 : ℝ}
    (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2) (g : Gains N) :
    0 ≤ gainReg D mu1 mu2 g := by
  unfold gainReg
  apply Finset.sum_nonneg
  intro p _
  split_ifs with h
  · have hw := le_of_lt (stepWeight_pos D p h)
    positivity
  · exact le_rfl

private lemma gainReg_smul (D : ObsSetup S N M Nx Ny) (mu1 mu2 : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (g : Gains N) :
    gainReg D mu1 mu2 (t • g) = t ^ 2 * gainReg D mu1 mu2 g := by
  unfold gainReg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · simp only [Pi.smul_apply]
    rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht]
    ring
  · ring

private def singleGain (p : GainIdx N) : Gains N :=
  fun r => if r = p then (1 : ℂ) else 0

private lemma dataLoss_nonneg (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (g : Gains N) :
    0 ≤ dataLoss D x g := by
  unfold dataLoss
  apply Finset.sum_nonneg
  intro k _
  have hs := D.sigma_pos k
  positivity

private lemma dataLoss_smul_single (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (t : ℝ) (p : GainIdx N) :
    dataLoss D x (t • singleGain p) = dataLoss D x 0 := by
  unfold dataLoss
  apply Finset.sum_congr rfl
  intro k _
  have hne : D.first k ≠ D.second k := by
    intro h
    exact D.first_ne_second k (congrArg Sigma.fst h)
  have hprod :
      (t • singleGain p) (D.first k) * starRingEnd ℂ ((t • singleGain p) (D.second k)) = 0 := by
    simp only [Pi.smul_apply, singleGain]
    by_cases h1 : D.first k = p
    · have h2 : D.second k ≠ p := fun h2 => hne (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]
  rw [mul_assoc, hprod, mul_zero, zero_sub, norm_neg]
  simp

private lemma not_convexOn_gainObjective (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 mu2 : ℝ) (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2) (hv : ∃ k, D.vobs k ≠ 0) :
    ¬ ConvexOn ℝ Set.univ (gainObjective D x mu1 mu2) := by
  rcases hv with ⟨k0, hk0⟩
  intro hconv
  set p0 := D.first k0
  set q0 := D.second k0
  have hpq : p0 ≠ q0 := fun h => D.first_ne_second k0 (congrArg Sigma.fst h)
  set vnorm := ‖D.vobs k0‖
  have hvpos : 0 < vnorm := norm_pos_iff.mpr hk0
  set ynorm := ‖visFT D x k0‖
  have hynonneg : 0 ≤ ynorm := norm_nonneg _
  set s2 := 2 * D.sigma k0 ^ 2
  have hs2pos : 0 < s2 := by
    have := D.sigma_pos k0
    positivity
  set clead := vnorm ^ 2 / (64 * s2)
  have hclead : 0 < clead := by positivity
  set D0 := dataLoss D x 0
  have hD0 : 0 ≤ D0 := dataLoss_nonneg D x 0
  set C := (gainReg D mu1 mu2 (singleGain p0) + gainReg D mu1 mu2 (singleGain q0)) / 2
  have hC : 0 ≤ C := by
    have h1 := gainReg_nonneg D hmu1 hmu2 (singleGain p0)
    have h2 := gainReg_nonneg D hmu1 hmu2 (singleGain q0)
    dsimp only [C]
    linarith
  set t : ℝ := max 1 (max (8 * ynorm / vnorm) ((D0 + C) / clead + 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := by linarith
  have hty : 8 * ynorm / vnorm ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have htc : (D0 + C) / clead + 1 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht_le_sq : t ≤ t ^ 2 := by nlinarith
  set g1 : Gains N := t • singleGain p0
  set g2 : Gains N := t • singleGain q0
  set gm : Gains N := (1 / 2 : ℝ) • g1 + (1 / 2 : ℝ) • g2
  have hmid := hconv.2 (Set.mem_univ g1) (Set.mem_univ g2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  -- Evaluate the RHS of convexity inequality
  have hrhs : (1 / 2 : ℝ) • gainObjective D x mu1 mu2 g1 +
      (1 / 2 : ℝ) • gainObjective D x mu1 mu2 g2 = D0 + C * t ^ 2 := by
    simp only [gainObjective, smul_eq_mul, g1, g2]
    rw [dataLoss_smul_single, dataLoss_smul_single, gainReg_smul D mu1 mu2 ht0,
      gainReg_smul D mu1 mu2 ht0]
    dsimp only [D0, C]
    ring
  -- Lower bound the LHS of convexity inequality
  have hgm_p0 : gm p0 = ((t / 2 : ℝ) : ℂ) := by
    simp only [gm, g1, g2, Pi.add_apply, Pi.smul_apply, singleGain, ↓reduceIte,
      hpq, Complex.real_smul]
    push_cast
    ring
  have hgm_q0 : gm q0 = ((t / 2 : ℝ) : ℂ) := by
    simp only [gm, g1, g2, Pi.add_apply, Pi.smul_apply, singleGain, ↓reduceIte,
      hpq.symm, Complex.real_smul]
    push_cast
    ring
  have hprod : D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0) =
      D.vobs k0 * ((t ^ 2 / 4 : ℝ) : ℂ) := by
    rw [hgm_p0, hgm_q0, Complex.conj_ofReal]
    push_cast
    ring
  have hnorm_prod : ‖D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0)‖ = vnorm * (t ^ 2 / 4) := by
    rw [hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hny : 2 * ynorm ≤ vnorm * (t ^ 2 / 4) := by
    have h1 : 8 * ynorm ≤ t * vnorm := (div_le_iff₀ hvpos).mp hty
    nlinarith
  have hnorm_diff : vnorm * (t ^ 2 / 8) ≤
      ‖D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0) - visFT D x k0‖ := by
    have hrev := norm_sub_norm_le (D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0)) (visFT D x k0)
    rw [hnorm_prod] at hrev
    change vnorm * (t ^ 2 / 4) - ynorm ≤ _ at hrev
    linarith
  have hterm_ge : clead * t ^ 4 ≤
      ‖D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0) - visFT D x k0‖ ^ 2 / s2 := by
    have hsq : (vnorm * (t ^ 2 / 8)) ^ 2 ≤
        ‖D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0) - visFT D x k0‖ ^ 2 := by
      nlinarith [show 0 ≤ vnorm * (t ^ 2 / 8) by positivity]
    have hdiv : (vnorm * (t ^ 2 / 8)) ^ 2 / s2 ≤
        ‖D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0) - visFT D x k0‖ ^ 2 / s2 :=
      div_le_div_of_nonneg_right hsq (le_of_lt hs2pos)
    have heq : clead * t ^ 4 = (vnorm * (t ^ 2 / 8)) ^ 2 / s2 := by
      dsimp only [clead]
      ring
    linarith
  have hlhs_ge : clead * t ^ 4 ≤ gainObjective D x mu1 mu2 gm := by
    unfold gainObjective
    have hreg := gainReg_nonneg D hmu1 hmu2 gm
    have hdata : ‖D.vobs k0 * gm p0 * starRingEnd ℂ (gm q0) - visFT D x k0‖ ^ 2 / s2 ≤
        dataLoss D x gm := by
      unfold dataLoss
      dsimp only [s2, p0, q0]
      exact Finset.single_le_sum
        (f := fun k =>
          ‖D.vobs k * gm (D.first k) * starRingEnd ℂ (gm (D.second k)) - visFT D x k‖ ^ 2 /
            (2 * D.sigma k ^ 2))
        (fun k _ => by have := D.sigma_pos k; positivity)
        (Finset.mem_univ k0)
    linarith
  have hstrict : D0 + C * t ^ 2 < clead * t ^ 4 := by
    have h1 : D0 + C + clead ≤ clead * t := by
      have := (div_le_iff₀ hclead).mp (by linarith : (D0 + C) / clead ≤ t - 1)
      linarith
    have h2 : D0 + C < clead * t ^ 2 := by nlinarith
    have h3 : (D0 + C) * t ^ 2 < (clead * t ^ 2) * t ^ 2 := by
      have ht2pos : 0 < t ^ 2 := by nlinarith
      nlinarith
    have ht2ge1 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  change gainObjective D x mu1 mu2 gm ≤ _ at hmid
  rw [hrhs] at hmid
  linarith

-- Part 2: Polynomial representation when mu2 = 0

private noncomputable def varRe (p : GainIdx N) : MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.X (p, 0)

private noncomputable def varIm (p : GainIdx N) : MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.X (p, 1)

private lemma eval_varRe (g : Gains N) (p : GainIdx N) :
    MvPolynomial.eval (gainCoords g) (varRe p) = (g p).re := by
  simp [varRe, gainCoords]

private lemma eval_varIm (g : Gains N) (p : GainIdx N) :
    MvPolynomial.eval (gainCoords g) (varIm p) = (g p).im := by
  simp [varIm, gainCoords]

private noncomputable def quadRe (D : ObsSetup S N M Nx Ny) (k : Fin M) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.C (D.vobs k).re * (varRe (D.first k) * varRe (D.second k) +
      varIm (D.first k) * varIm (D.second k)) -
    MvPolynomial.C (D.vobs k).im * (varIm (D.first k) * varRe (D.second k) -
      varRe (D.first k) * varIm (D.second k))

private noncomputable def quadIm (D : ObsSetup S N M Nx Ny) (k : Fin M) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.C (D.vobs k).re * (varIm (D.first k) * varRe (D.second k) -
      varRe (D.first k) * varIm (D.second k)) +
    MvPolynomial.C (D.vobs k).im * (varRe (D.first k) * varRe (D.second k) +
      varIm (D.first k) * varIm (D.second k))

private noncomputable def dataPolyTerm (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (k : Fin M) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.C (1 / (2 * D.sigma k ^ 2)) *
    ((quadRe D k - MvPolynomial.C (visFT D x k).re) ^ 2 +
      (quadIm D k - MvPolynomial.C (visFT D x k).im) ^ 2)

private noncomputable def regPolyTerm (D : ObsSetup S N M Nx Ny) (mu1 : ℝ) (p : GainIdx N) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  if h : 0 < p.2.val then
    MvPolynomial.C (stepWeight D p h * mu1) *
      ((varRe p - varRe (predIdx p h)) ^ 2 + (varIm p - varIm (predIdx p h)) ^ 2)
  else 0

private noncomputable def gainObjPoly (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (mu1 : ℝ) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  (∑ k, dataPolyTerm D x k) + (∑ p, regPolyTerm D mu1 p)

private lemma eval_dataPolyTerm (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (k : Fin M) (g : Gains N) :
    MvPolynomial.eval (gainCoords g) (dataPolyTerm D x k) =
      ‖D.vobs k * g (D.first k) * starRingEnd ℂ (g (D.second k)) - visFT D x k‖ ^ 2 /
        (2 * D.sigma k ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [dataPolyTerm, quadRe, quadIm, map_mul, map_add, map_sub, map_pow,
    MvPolynomial.eval_C, eval_varRe, eval_varIm]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma eval_regPolyTerm (D : ObsSetup S N M Nx Ny) (mu1 : ℝ)
    (p : GainIdx N) (g : Gains N) :
    MvPolynomial.eval (gainCoords g) (regPolyTerm D mu1 p) =
      if h : 0 < p.2.val then
        stepWeight D p h * (mu1 * ‖g p - g (predIdx p h)‖ ^ 2 +
          0 * (‖g p‖ - ‖g (predIdx p h)‖) ^ 2)
      else 0 := by
  unfold regPolyTerm
  split_ifs with h
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_mul, map_add, map_sub, map_pow, MvPolynomial.eval_C,
      eval_varRe, eval_varIm, Complex.sub_re, Complex.sub_im]
    ring
  · simp

private lemma eval_gainObjPoly (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 : ℝ) (g : Gains N) :
    MvPolynomial.eval (gainCoords g) (gainObjPoly D x mu1) =
      gainObjective D x mu1 0 g := by
  simp only [gainObjPoly, gainObjective, dataLoss, gainReg, map_add, map_sum,
    eval_dataPolyTerm, eval_regPolyTerm]

private lemma totalDegree_varRe_le (p : GainIdx N) : (varRe p).totalDegree ≤ 1 := by
  unfold varRe
  exact le_of_eq (MvPolynomial.totalDegree_X _)

private lemma totalDegree_varIm_le (p : GainIdx N) : (varIm p).totalDegree ≤ 1 := by
  unfold varIm
  exact le_of_eq (MvPolynomial.totalDegree_X _)

private lemma totalDegree_mul_vars_le (a b : MvPolynomial (GainIdx N × Fin 2) ℝ)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
    (a * b).totalDegree ≤ 2 := by
  calc (a * b).totalDegree ≤ a.totalDegree + b.totalDegree := MvPolynomial.totalDegree_mul a b
    _ ≤ 1 + 1 := Nat.add_le_add ha hb
    _ = 2 := rfl

private lemma totalDegree_C_mul_le (c : ℝ) (P : MvPolynomial (GainIdx N × Fin 2) ℝ) :
    (MvPolynomial.C c * P).totalDegree ≤ P.totalDegree := by
  calc (MvPolynomial.C c * P).totalDegree
      ≤ (MvPolynomial.C c).totalDegree + P.totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = P.totalDegree := by simp

private lemma totalDegree_quadRe_le (D : ObsSetup S N M Nx Ny) (k : Fin M) :
    (quadRe D k).totalDegree ≤ 2 := by
  unfold quadRe
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
      (totalDegree_mul_vars_le _ _ (totalDegree_varRe_le _) (totalDegree_varRe_le _))
      (totalDegree_mul_vars_le _ _ (totalDegree_varIm_le _) (totalDegree_varIm_le _)))
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
      (totalDegree_mul_vars_le _ _ (totalDegree_varIm_le _) (totalDegree_varRe_le _))
      (totalDegree_mul_vars_le _ _ (totalDegree_varRe_le _) (totalDegree_varIm_le _)))

private lemma totalDegree_quadIm_le (D : ObsSetup S N M Nx Ny) (k : Fin M) :
    (quadIm D k).totalDegree ≤ 2 := by
  unfold quadIm
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
      (totalDegree_mul_vars_le _ _ (totalDegree_varIm_le _) (totalDegree_varRe_le _))
      (totalDegree_mul_vars_le _ _ (totalDegree_varRe_le _) (totalDegree_varIm_le _)))
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
      (totalDegree_mul_vars_le _ _ (totalDegree_varRe_le _) (totalDegree_varRe_le _))
      (totalDegree_mul_vars_le _ _ (totalDegree_varIm_le _) (totalDegree_varIm_le _)))

private lemma totalDegree_dataPolyTerm_le (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (k : Fin M) :
    (dataPolyTerm D x k).totalDegree ≤ 4 := by
  unfold dataPolyTerm
  refine le_trans (totalDegree_C_mul_le _ _) ?_
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · calc ((quadRe D k - MvPolynomial.C (visFT D x k).re) ^ 2).totalDegree
        ≤ 2 * (quadRe D k - MvPolynomial.C (visFT D x k).re).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 (le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (totalDegree_quadRe_le D k) (by simp)))
      _ = 4 := rfl
  · calc ((quadIm D k - MvPolynomial.C (visFT D x k).im) ^ 2).totalDegree
        ≤ 2 * (quadIm D k - MvPolynomial.C (visFT D x k).im).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 (le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (totalDegree_quadIm_le D k) (by simp)))
      _ = 4 := rfl

private lemma totalDegree_regPolyTerm_le (D : ObsSetup S N M Nx Ny) (mu1 : ℝ) (p : GainIdx N) :
    (regPolyTerm D mu1 p).totalDegree ≤ 2 := by
  unfold regPolyTerm
  split_ifs with h
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · calc ((varRe p - varRe (predIdx p h)) ^ 2).totalDegree
          ≤ 2 * (varRe p - varRe (predIdx p h)).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (le_trans (MvPolynomial.totalDegree_sub _ _)
            (max_le (totalDegree_varRe_le _) (totalDegree_varRe_le _)))
        _ = 2 := rfl
    · calc ((varIm p - varIm (predIdx p h)) ^ 2).totalDegree
          ≤ 2 * (varIm p - varIm (predIdx p h)).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (le_trans (MvPolynomial.totalDegree_sub _ _)
            (max_le (totalDegree_varIm_le _) (totalDegree_varIm_le _)))
        _ = 2 := rfl
  · simp

private lemma totalDegree_gainObjPoly_le (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (mu1 : ℝ) :
    (gainObjPoly D x mu1).totalDegree ≤ 4 := by
  unfold gainObjPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact le_trans (MvPolynomial.totalDegree_finsetSum _ _)
      (Finset.sup_le fun k _ => totalDegree_dataPolyTerm_le D x k)
  · exact le_trans (MvPolynomial.totalDegree_finsetSum _ _)
      (Finset.sup_le fun p _ => le_trans (totalDegree_regPolyTerm_le D mu1 p) (by omega))

private noncomputable def deg4Term (D : ObsSetup S N M Nx Ny) (k : Fin M) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.C (1 / (2 * D.sigma k ^ 2) * ‖D.vobs k‖ ^ 2) *
    ((varRe (D.first k) ^ 2 + varIm (D.first k) ^ 2) *
      (varRe (D.second k) ^ 2 + varIm (D.second k) ^ 2))

private noncomputable def lowTerm (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (k : Fin M) :
    MvPolynomial (GainIdx N × Fin 2) ℝ :=
  MvPolynomial.C (1 / (2 * D.sigma k ^ 2)) *
    (- 2 * MvPolynomial.C (visFT D x k).re * quadRe D k +
      MvPolynomial.C ((visFT D x k).re ^ 2) -
      2 * MvPolynomial.C (visFT D x k).im * quadIm D k +
      MvPolynomial.C ((visFT D x k).im ^ 2))

private lemma dataPolyTerm_eq_add (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (k : Fin M) :
    dataPolyTerm D x k = deg4Term D k + lowTerm D x k := by
  have hnorm : ‖D.vobs k‖ ^ 2 = (D.vobs k).re ^ 2 + (D.vobs k).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold dataPolyTerm deg4Term lowTerm quadRe quadIm
  rw [hnorm]
  simp only [map_mul, map_add, map_pow]
  ring

private lemma totalDegree_lowTerm_le (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (k : Fin M) :
    (lowTerm D x k).totalDegree ≤ 2 := by
  unfold lowTerm
  refine le_trans (totalDegree_C_mul_le _ _) ?_
  refine le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    have h1 : (-2 * MvPolynomial.C (visFT D x k).re * quadRe D k) =
        MvPolynomial.C (-2 * (visFT D x k).re) * quadRe D k := by
      simp [map_mul, map_neg, map_ofNat]
    rw [h1]
    exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_quadRe_le D k)
  · have h2 : (2 * MvPolynomial.C (visFT D x k).im * quadIm D k) =
        MvPolynomial.C (2 * (visFT D x k).im) * quadIm D k := by
      simp [map_mul, map_ofNat]
    rw [h2]
    exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_quadIm_le D k)

private lemma coeff_eq_zero_of_totalDegree_lt {σ : Type*} (P : MvPolynomial σ ℝ)
    {m : σ →₀ ℕ} (h : P.totalDegree < m.sum fun _ e => e) :
    MvPolynomial.coeff m P = 0 := by
  by_contra hc
  have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
  have hle : (m.sum fun _ e => e) ≤ P.totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hmem
  omega

private lemma C_mul_X_sq_mul_X_sq {σ : Type*} (c : ℝ) (a b : σ) :
    MvPolynomial.C c * (MvPolynomial.X a ^ 2 * MvPolynomial.X b ^ 2) =
      MvPolynomial.monomial (Finsupp.single a 2 + Finsupp.single b 2) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, mul_one, mul_one]

private lemma coeff_deg4Term_nonneg (D : ObsSetup S N M Nx Ny) (k : Fin M)
    (m : (GainIdx N × Fin 2) →₀ ℕ) :
    0 ≤ MvPolynomial.coeff m (deg4Term D k) := by
  set c : ℝ := 1 / (2 * D.sigma k ^ 2) * ‖D.vobs k‖ ^ 2
  have hc : 0 ≤ c := by
    have := D.sigma_pos k
    positivity
  have hexp : deg4Term D k =
      MvPolynomial.monomial (Finsupp.single (D.first k, 0) 2 + Finsupp.single (D.second k, 0) 2) c +
      MvPolynomial.monomial (Finsupp.single (D.first k, 0) 2 + Finsupp.single (D.second k, 1) 2) c +
      MvPolynomial.monomial (Finsupp.single (D.first k, 1) 2 + Finsupp.single (D.second k, 0) 2) c +
      MvPolynomial.monomial (Finsupp.single (D.first k, 1) 2 + Finsupp.single (D.second k, 1) 2) c := by
    unfold deg4Term varRe varIm
    change MvPolynomial.C c * _ = _
    rw [← C_mul_X_sq_mul_X_sq, ← C_mul_X_sq_mul_X_sq, ← C_mul_X_sq_mul_X_sq,
      ← C_mul_X_sq_mul_X_sq]
    ring
  rw [hexp]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
  split_ifs <;> linarith

private lemma coeff_deg4Term_self_pos (D : ObsSetup S N M Nx Ny) {k0 : Fin M}
    (hk0 : D.vobs k0 ≠ 0) :
    0 < MvPolynomial.coeff
      (Finsupp.single (D.first k0, (0 : Fin 2)) 2 + Finsupp.single (D.second k0, (0 : Fin 2)) 2)
      (deg4Term D k0) := by
  set m := Finsupp.single (D.first k0, (0 : Fin 2)) 2 + Finsupp.single (D.second k0, (0 : Fin 2)) 2
  set c : ℝ := 1 / (2 * D.sigma k0 ^ 2) * ‖D.vobs k0‖ ^ 2
  have hc : 0 < c := by
    have hs := D.sigma_pos k0
    have hv : 0 < ‖D.vobs k0‖ := norm_pos_iff.mpr hk0
    positivity
  have hexp : deg4Term D k0 =
      MvPolynomial.monomial m c +
      MvPolynomial.monomial (Finsupp.single (D.first k0, 0) 2 + Finsupp.single (D.second k0, 1) 2) c +
      MvPolynomial.monomial (Finsupp.single (D.first k0, 1) 2 + Finsupp.single (D.second k0, 0) 2) c +
      MvPolynomial.monomial (Finsupp.single (D.first k0, 1) 2 + Finsupp.single (D.second k0, 1) 2) c := by
    unfold deg4Term varRe varIm
    change MvPolynomial.C c * _ = _
    rw [← C_mul_X_sq_mul_X_sq, ← C_mul_X_sq_mul_X_sq, ← C_mul_X_sq_mul_X_sq,
      ← C_mul_X_sq_mul_X_sq]
    ring
  rw [hexp]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ↓reduceIte]
  split_ifs <;> linarith

private lemma totalDegree_gainObjPoly_eq_four (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 : ℝ) (hv : ∃ k, D.vobs k ≠ 0) :
    (gainObjPoly D x mu1).totalDegree = 4 := by
  apply le_antisymm (totalDegree_gainObjPoly_le D x mu1)
  rcases hv with ⟨k0, hk0⟩
  set m : (GainIdx N × Fin 2) →₀ ℕ :=
    Finsupp.single (D.first k0, (0 : Fin 2)) 2 + Finsupp.single (D.second k0, (0 : Fin 2)) 2
  have hm_deg : (m.sum fun _ e => e) = 4 := by
    dsimp only [m]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp [Finsupp.sum_single_index]
  have hcoeff_pos : 0 < MvPolynomial.coeff m (gainObjPoly D x mu1) := by
    unfold gainObjPoly
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    have hreg0 : ∑ p : GainIdx N, MvPolynomial.coeff m (regPolyTerm D mu1 p) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      exact coeff_eq_zero_of_totalDegree_lt _ (by have := totalDegree_regPolyTerm_le D mu1 p; omega)
    rw [hreg0, add_zero]
    have hsplit : ∑ k : Fin M, MvPolynomial.coeff m (dataPolyTerm D x k) =
        ∑ k : Fin M, MvPolynomial.coeff m (deg4Term D k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [dataPolyTerm_eq_add, MvPolynomial.coeff_add]
      have hlow0 : MvPolynomial.coeff m (lowTerm D x k) = 0 :=
        coeff_eq_zero_of_totalDegree_lt _ (by have := totalDegree_lowTerm_le D x k; omega)
      rw [hlow0, add_zero]
    rw [hsplit]
    exact lt_of_lt_of_le (coeff_deg4Term_self_pos D hk0)
      (Finset.single_le_sum (fun k _ => coeff_deg4Term_nonneg D k m) (Finset.mem_univ k0))
  have hmem : m ∈ (gainObjPoly D x mu1).support :=
    MvPolynomial.mem_support_iff.mpr (ne_of_gt hcoeff_pos)
  rw [← hm_deg]
  unfold MvPolynomial.totalDegree
  exact Finset.le_sup (f := fun s : (GainIdx N × Fin 2) →₀ ℕ => s.sum fun _ e => e) hmem

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] {N : S → ℕ}
    {M Nx Ny : ℕ} (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) (hx : x ∈ nonnegImages)
    (mu1 mu2 : ℝ) (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2) (hv : ∃ k, D.vobs k ≠ 0) :
    ¬ ConvexOn ℝ Set.univ (gainObjective D x mu1 mu2) ∧
    (mu2 = 0 → ∃ P : MvPolynomial (GainIdx N × Fin 2) ℝ, P.totalDegree = 4 ∧
      ∀ g : Gains N, MvPolynomial.eval (gainCoords g) P = gainObjective D x mu1 mu2 g) := by
  refine ⟨not_convexOn_gainObjective D x mu1 mu2 hmu1 hmu2 hv, ?_⟩
  intro hmu2_zero
  subst hmu2_zero
  exact ⟨gainObjPoly D x mu1, totalDegree_gainObjPoly_eq_four D x mu1 hv,
    eval_gainObjPoly D x mu1⟩
