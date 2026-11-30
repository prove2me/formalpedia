-- Prove2me | solution 1 for LeeYangGap.SpectralGap.moment_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:41.585042+00:00
-- url     : https://prove2.me/submissions/0e97edcc-7c34-45e3-8854-1ae6135e725e

import Mathlib
import Theorems.hex_c3.hex_21.Thm_LeeYangGap_SpectralGap_trotter_moments_sym
import Theorems.hex_41.hex_59.Thm_LeeYangGap_SpectralGap_trotter_sym_facts
import Theorems.hex_5c.hex_7d.Thm_LeeYangGap_SpectralGap_moment_ratio_lipschitz
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace MCAux

lemma zProduct_norm_le {n : ℕ} (S : Finset (Fin n)) : ‖zProduct S‖ ≤ 1 := by
  unfold zProduct
  rw [Matrix.l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr ?_
  intro x
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  split_ifs <;> simp

lemma smul_exp_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι) (a b : ℂ) :
    mexp (a • H) * mexp (b • H) = mexp ((a + b) • H) := by
  unfold mexp
  rw [add_smul, Matrix.exp_add_of_commute]
  exact (Commute.refl H).smul_left a |>.smul_right b

lemma twoPoint_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H A B : Operator ι) (β t : ℝ) :
    twoPoint H A B β t = (partition H β)⁻¹ *
      Matrix.trace (A * mexp ((-t : ℂ) • H) * B * mexp ((-(β - t) : ℂ) • H)) := by
  unfold twoPoint gibbs
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    smul_exp_mul_exp]
  rw [show ((t : ℂ) + -(β : ℂ)) = -((β : ℂ) - t) by ring]
  rw [Matrix.trace_mul_comm,
    show A * mexp (-(t : ℂ) • H) * B * mexp (-((β : ℂ) - t) • H) =
      (A * mexp (-(t : ℂ) • H) * B) * mexp (-((β : ℂ) - t) • H) by rfl,
    Matrix.trace_mul_comm _ (mexp (-((β : ℂ) - t) • H))]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

lemma mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (H A : Operator ι) (β : ℝ) :
    mean H A β = (partition H β)⁻¹ * Matrix.trace (A * mexp ((-β : ℂ) • H)) := by
  unfold mean gibbs
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm]

lemma exp_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι) (ε : ℝ) (c : ℂ) (j : ℕ)
    (hc : c = (j : ℂ) * ε) : mexp ((-c) • H) = (mexp ((-ε : ℂ) • H)) ^ j := by
  unfold mexp
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc]
  congr 2
  ring

lemma bound_arith (β ε Γ W : ℝ) (M : ℕ) (hε : 0 < ε) (hΓ : 0 ≤ Γ) (hW : 0 ≤ W)
    (hMε : (M : ℝ) * ε = β) (hx : ε * Γ ≤ 1 / 2) :
    2 * (M : ℝ) * (2 * ε ^ 2 * Γ ^ 2 / Real.exp (-(ε * Γ))) ≤ 16 * (β * Γ ^ 2 + W) * ε := by
  have he : Real.exp (ε * Γ) ≤ 4 := by
    have h1 : Real.exp (ε * Γ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_lt_d9
    linarith
  rw [Real.exp_neg, div_inv_eq_mul]
  have hβ : 0 ≤ β := by rw [← hMε]; positivity
  have key : 2 * (M : ℝ) * (2 * ε ^ 2 * Γ ^ 2 * Real.exp (ε * Γ)) =
      4 * β * ε * Γ ^ 2 * Real.exp (ε * Γ) := by rw [← hMε]; ring
  rw [key]
  have : 4 * β * ε * Γ ^ 2 * Real.exp (ε * Γ) ≤ 4 * β * ε * Γ ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left he (by positivity)
  nlinarith [mul_nonneg hW hε.le]

end MCAux

open MCAux in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (hS : S.Nonempty) (M : ℕ) (hM : 2 ≤ M) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M)
    (hε : stepSize β M * gamma B h ≤ 1/2)
    (hCT : cT B h β * stepSize β M ≤ 1) :
    ‖twoPoint (fieldHamiltonian B h) (zProduct S) (zProduct S) β (k * stepSize β M) -
      trotterMomentTwo B h β M S k‖ ≤ 16 * (β * (gamma B h)^2 + weight B) * stepSize β M ∧
    ‖mean (fieldHamiltonian B h) (zProduct S) β - trotterMomentOne B h β M S‖ ≤
      16 * (β * (gamma B h)^2 + weight B) * stepSize β M := by
  set ε := stepSize β M with hεdef
  set H := fieldHamiltonian B h with hHdef
  set T := mexp ((-ε : ℂ) • H) with hT
  set R := trotterSym B h ε with hRdef
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hε0 : 0 < ε := by rw [hεdef]; unfold stepSize; positivity
  have hMε : (M : ℝ) * ε = β := by rw [hεdef]; unfold stepSize; field_simp [hMpos.ne']
  have hW := ((field_basic B h).2 hLY).1
  have hΓ : 0 ≤ gamma B h := by
    unfold gamma
    have : (0:ℝ) ≤ n := by positivity
    nlinarith [hh.le]
  obtain ⟨-, hRpos, hTpos, hη⟩ := trotter_sym_facts B hLY h hh.le ε hε0 hε
  have hZ := zProduct_norm_le S
  have hone : ‖(1 : QOp n)‖ ≤ 1 := norm_one.le
  have hb : 0 < Real.exp (-(ε * gamma B h)) := Real.exp_pos _
  have hfin := bound_arith β ε (gamma B h) (weight B) M hε0 hΓ hW hMε hε
  have hTM : mexp ((-β : ℂ) • H) = T ^ M := by
    rw [hT]; apply exp_eq_pow; rw [← hMε]; push_cast; ring
  have hsym := trotter_moments_sym B h β M hM1 S k hkM.le
  rw [← hεdef] at hsym
  constructor
  · have hTk : mexp ((-((k * ε : ℝ) : ℂ)) • H) = T ^ k := by
      rw [hT]; apply exp_eq_pow; push_cast; ring
    have hTl : mexp ((-((β : ℂ) - ((k * ε : ℝ) : ℂ))) • H) = T ^ (M - k) := by
      rw [hT]; apply exp_eq_pow; rw [← hMε]; push_cast [Nat.cast_sub hkM.le]; ring
    have e1 : twoPoint H (zProduct S) (zProduct S) β (k * ε) =
        Matrix.trace (zProduct S * T ^ k * zProduct S * T ^ (M - k)) /
          Matrix.trace (T ^ (k + (M - k))) := by
      rw [twoPoint_eq, hTk, hTl, Nat.add_sub_cancel' hkM.le, div_eq_inv_mul]
      unfold partition; rw [hTM]
    rw [e1, hsym.2, norm_sub_rev]
    have key := moment_ratio_lipschitz R T _ _ hb hRpos hTpos hη (zProduct S) (zProduct S) hZ hZ
      k (M - k)
    rw [Nat.add_sub_cancel' hkM.le] at key ⊢
    have hcast : ((k : ℝ) + ((M - k : ℕ) : ℝ)) = M := by
      rw [Nat.cast_sub hkM.le]; ring
    rw [hcast] at key
    exact key.trans hfin
  · have e1 : mean H (zProduct S) β =
        Matrix.trace (zProduct S * T ^ M * 1 * T ^ 0) / Matrix.trace (T ^ (M + 0)) := by
      rw [mean_eq, hTM, div_eq_inv_mul]; unfold partition; rw [hTM]; simp
    have key := moment_ratio_lipschitz R T _ _ hb hRpos hTpos hη (zProduct S) 1 hZ hone M 0
    rw [e1, hsym.1, norm_sub_rev]
    simp only [pow_zero, Matrix.mul_one, add_zero, Nat.cast_zero] at key ⊢
    exact key.trans hfin
