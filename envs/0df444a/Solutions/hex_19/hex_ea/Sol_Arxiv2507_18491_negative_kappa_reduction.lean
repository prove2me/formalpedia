-- Prove2me | solution 1 for Arxiv2507_18491.negative_kappa_reduction
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:18:52.66966+00:00
-- url     : https://prove2.me/submissions/67c54e9e-b8c4-4517-8986-a90ee9181383

import Mathlib
import Definitions.hex_6c.hex_7d.Def_Arxiv2507_18491_Basic

open MeasureTheory Filter Topology

namespace Sol_FMM_negkappa
open Arxiv2507_18491

/-- Reflection of `ℝ²` in the line through the origin at angle `φ`. -/
noncomputable def Rp (φ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (2 * φ) * p.1 + Real.sin (2 * φ) * p.2, Real.sin (2 * φ) * p.1 - Real.cos (2 * φ) * p.2)

/-- The same reflection on `ℂ`, as a linear isometry. -/
noncomputable def gC (φ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (rotation (Circle.exp (2 * φ)))

lemma gC_apply (φ : ℝ) (w : ℂ) :
    Complex.measurableEquivRealProd (gC φ w) = Rp φ (Complex.measurableEquivRealProd w) := by
  simp only [gC, LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply,
    Circle.coe_exp, Complex.measurableEquivRealProd_apply, Rp]
  rw [show ((2 * φ : ℝ) : ℂ) * Complex.I = ((2 * φ : ℝ) : ℂ) * Complex.I from rfl,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Prod.mk.injEq]
  constructor <;> ring

lemma integral_reflect (φ : ℝ) (F : ℝ × ℝ → ℂ) : ∫ p, F p = ∫ p, F (Rp φ p) := by
  have e := Complex.volume_preserving_equiv_real_prod
  rw [← e.integral_comp' F, ← e.integral_comp' (fun p => F (Rp φ p))]
  rw [← ((gC φ).measurePreserving.integral_comp (gC φ).toHomeomorph.measurableEmbedding
    (fun w => F (Complex.measurableEquivRealProd w)))]
  congr 1
  funext w
  rw [gC_apply]

lemma sq_Rp (φ : ℝ) (p : ℝ × ℝ) : (Rp φ p).1 ^ 2 + (Rp φ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp only [Rp]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq (2 * φ)

lemma krho_Rp (φ : ℝ) (p : ℝ × ℝ) : krhoOf (Rp φ p).1 (Rp φ p).2 = krhoOf p.1 p.2 := by
  unfold krhoOf; rw [sq_Rp]

lemma calE_Rp (s k k' : ℝ) (r r' : ℝ × ℝ × ℝ) (rho φ : ℝ)
    (hx : r.1 - r'.1 = rho * Real.cos φ) (hy : r.2.1 - r'.2.1 = rho * Real.sin φ) (p : ℝ × ℝ) :
    calE s k k' (Rp φ p).1 (Rp φ p).2 r r' = calE s k k' p.1 p.2 r r' := by
  unfold calE
  rw [krho_Rp]
  congr 2
  have hx' : (r.1 : ℂ) - r'.1 = ((rho * Real.cos φ : ℝ) : ℂ) := by rw [← hx]; push_cast; ring
  have hy' : (r.2.1 : ℂ) - r'.2.1 = ((rho * Real.sin φ : ℝ) : ℂ) := by rw [← hy]; push_cast; ring
  rw [hx', hy']
  have key : (Rp φ p).1 * (rho * Real.cos φ) + (Rp φ p).2 * (rho * Real.sin φ) =
      p.1 * (rho * Real.cos φ) + p.2 * (rho * Real.sin φ) := by
    simp only [Rp, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (2 * rho * p.1 * Real.cos φ) * Real.sin_sq_add_cos_sq φ
  have := congrArg (fun t : ℝ => Complex.I * (t : ℂ)) key
  push_cast at this ⊢
  exact this

lemma eia_Rp (φ : ℝ) (p : ℝ × ℝ) (N : ℤ) :
    eia (Rp φ p).1 (Rp φ p).2 ^ N =
      Complex.exp (2 * Complex.I * (N : ℂ) * φ) * eia p.1 p.2 ^ (-N) := by
  by_cases h0 : krhoOf p.1 p.2 = 0
  · have h0' : krhoOf (Rp φ p).1 (Rp φ p).2 = 0 := by rw [krho_Rp]; exact h0
    have e1 : eia p.1 p.2 = 0 := by simp [eia, h0]
    have e2 : eia (Rp φ p).1 (Rp φ p).2 = 0 := by simp [eia, h0']
    rw [e1, e2]
    by_cases hN : N = 0
    · subst hN; simp
    · rw [zero_zpow N hN, zero_zpow (-N) (neg_ne_zero.2 hN), mul_zero]
  · have hr : (krhoOf p.1 p.2 : ℂ) ≠ 0 := by exact_mod_cast h0
    have hsq : (krhoOf p.1 p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsqC : (krhoOf p.1 p.2 : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
      exact_mod_cast hsq
    have hne : eia p.1 p.2 ≠ 0 := by
      intro h
      unfold eia at h
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · have h1 := congrArg Complex.re h
        have h2 := congrArg Complex.im h
        simp at h1 h2
        apply h0; unfold krhoOf; rw [h1, h2]; simp
      · exact hr h
    have key : eia (Rp φ p).1 (Rp φ p).2 =
        Complex.exp (2 * Complex.I * φ) * (eia p.1 p.2)⁻¹ := by
      unfold eia
      rw [krho_Rp, inv_div]
      rw [show 2 * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hw : (p.1 : ℂ) + p.2 * Complex.I ≠ 0 := by
        intro h; apply hne; unfold eia; rw [h, zero_div]
      field_simp
      simp only [Rp]
      push_cast
      have hw2 : (p.1 : ℂ) + Complex.I * p.2 ≠ 0 := by rwa [mul_comm Complex.I]
      rw [eq_div_iff hw2, hsqC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [key, mul_zpow, inv_zpow', ← Complex.exp_int_mul]
    congr 2
    ring

lemma neg_one_zpow_sub (A B : ℤ) : (-1 : ℂ) ^ (A - B) = (-1 : ℂ) ^ (A + B) := by
  rw [show A - B = (A + B) + 2 * (-B) by ring, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

lemma cCoef_neg (s : ℝ) (hs : s = 1 ∨ s = -1) (n : ℕ) (m : ℤ) (nu : ℕ) (mu : ℤ) :
    cCoef s n (-m) nu (-mu) = cCoef s n m nu mu := by
  unfold cCoef
  rcases hs with h | h <;> subst h
  · simp
  · congr 1
    push_cast
    rw [show (n : ℤ) + nu + -m + -mu = ((n : ℤ) + nu) - (m + mu) by ring,
      show (n : ℤ) + nu + m + mu = ((n : ℤ) + nu) + (m + mu) by ring, neg_one_zpow_sub]

end Sol_FMM_negkappa

open Arxiv2507_18491 Sol_FMM_negkappa in
theorem solution (P : ℕ → ℤ → ℂ → ℂ)
    (hP : ∀ (n : ℕ) (m : ℤ) (x : ℂ), P n (-m) x = (-1 : ℂ) ^ m * P n m x)
    (sigma : ℝ → ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k')
    (n nu : ℕ) (m mu : ℤ) (hm : |m| ≤ n) (hmu : |mu| ≤ nu) (kappa : ℤ)
    (hkappa : kappa = -1 ∨ kappa = -2) (r r' : ℝ × ℝ × ℝ) (rho phi : ℝ) (hrho : 0 ≤ rho)
    (hx : r.1 - r'.1 = rho * Real.cos phi) (hy : r.2.1 - r'.2.1 = rho * Real.sin phi) :
    intI P sigma s k k' n (-m) kappa nu (-mu) r r' =
      (-1 : ℂ) ^ (m + mu) * Complex.exp (-2 * Complex.I * ((m - mu - kappa : ℤ) : ℂ) * phi) *
        intI P sigma s k k' n m (-kappa) nu mu r r' := by
  set N : ℤ := m - mu - kappa
  have hpt : ∀ p : ℝ × ℝ, intIIntegrand P sigma s k k' n (-m) kappa nu (-mu) r r' p =
      ((-1 : ℂ) ^ (m + mu) * Complex.exp (-2 * Complex.I * (N : ℂ) * phi)) *
        intIIntegrand P sigma s k k' n m (-kappa) nu mu r r' (Rp phi p) := by
    intro p
    unfold intIIntegrand
    rw [calE_Rp s k k' r r' rho phi hx hy, krho_Rp,
      show m - mu + -kappa = N by ring, show -m - -mu + kappa = -N by ring,
      eia_Rp, hP, hP, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have : Complex.exp (-2 * Complex.I * (N : ℂ) * phi) *
        Complex.exp (2 * Complex.I * (N : ℂ) * phi) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    linear_combination (-(calE s k k' p.1 p.2 r r' * eia p.1 p.2 ^ (-N) *
      ((-1) ^ m * (-1) ^ mu) * P n m (vkz k (krhoOf p.1 p.2) / k) *
      P nu mu (vkz k' (krhoOf p.1 p.2) / k') * sigma (krhoOf p.1 p.2))) * this
  unfold intI
  rw [cCoef_neg s hs, integral_reflect phi (intIIntegrand P sigma s k k' n m (-kappa) nu mu r r')]
  simp_rw [hpt]
  rw [integral_const_mul]
  ring
