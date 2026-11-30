-- Prove2me | solution 1 for WirtingerFlow.convergence_under_regularity
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:47:52.360131+00:00
-- url     : https://prove2.me/submissions/36ea471e-5605-4026-a8a3-4429e412b1bd

import Mathlib
import Definitions.hex_b4.hex_cd.Def_WirtingerFlow_Basic

open MeasureTheory ProbabilityTheory Complex Matrix

namespace WirtingerFlow

theorem _root_.solution {R : Type*} [Fintype R] [Nonempty R] {n : ℕ}
    (a : R → Sig n) (x : Sig n) (α β ε : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hRC : RegCond a x α β ε) (z0 : Sig n) (hz0 : phaseDist z0 x ≤ ε)
    (μ : ℝ) (hμ : 0 < μ) (hμβ : μ ≤ 2 / β) (τ : ℕ) :
    phaseDist (gdSeq a (meas a x) μ z0 τ) x ≤ ε ∧
      phaseDist (gdSeq a (meas a x) μ z0 τ) x ^ 2 ≤ (1 - 2 * μ / α) ^ τ * phaseDist z0 x ^ 2 := by
  have neI : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := Set.nonempty_Icc.mpr (by positivity)
  have att (z : Sig n) : ∃ φ, IsMinPhase z x φ := by
    let f := fun φ : ℝ => ‖z - Complex.exp ((φ : ℂ) * I) • x‖
    have hf : Continuous f := by unfold f; fun_prop
    exact (isCompact_Icc.image hf).sInf_mem (neI.image f)
  have nn (z : Sig n) : 0 ≤ phaseDist z x := by
    obtain ⟨φ, _, e⟩ := att z
    rw [← e]
    exact norm_nonneg _
  let q := 1 - 2 * μ / α
  have step (z : Sig n) (hz : phaseDist z x ≤ ε) :
      phaseDist (z - (μ : ℂ) • grad a (meas a x) z) x ^ 2 ≤ q * phaseDist z x ^ 2 := by
    obtain ⟨φ, hp⟩ := att z
    let g := grad a (meas a x) z
    let v := z - Complex.exp ((φ : ℂ) * I) • x
    have he : ‖v‖ = phaseDist z x := hp.2
    have hr : 1 / α * phaseDist z x ^ 2 + 1 / β * ‖g‖ ^ 2 ≤ (inner ℂ g v).re := hRC z hz φ hp
    have hd : phaseDist (z - (μ : ℂ) • g) x ≤ ‖(μ : ℂ) • g - v‖ := by
      rw [norm_sub_rev]
      unfold v
      rw [sub_right_comm]
      apply csInf_le ⟨0, by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _⟩
      exact ⟨φ, hp.1, rfl⟩
    have hs := sq_le_sq' (by linarith [nn (z - (μ : ℂ) • g), norm_nonneg ((μ : ℂ) • g - v)]) hd
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hμ, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul, he] at hs
    change phaseDist (z - (μ : ℂ) • g) x ^ 2 ≤ q * phaseDist z x ^ 2
    unfold q
    apply hs.trans
    have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * μ by positivity)
    have h2 := mul_nonneg (mul_nonneg hμ.le (sub_nonneg.mpr hμβ)) (sq_nonneg ‖g‖)
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith only [h1, h2]
  have hq : q ≤ 1 := by dsimp [q]; linarith [div_pos (show 0 < 2 * μ by positivity) hα]
  induction τ with
  | zero => simpa [gdSeq] using And.intro hz0 (le_refl (phaseDist z0 x ^ 2))
  | succ t ih =>
    let z := gdSeq a (meas a x) μ z0 t
    have hs := step z ih.1
    have hm := mul_le_mul_of_nonneg_right hq (sq_nonneg (phaseDist z x))
    constructor
    · change phaseDist (z - _ ) x ≤ ε
      have hz : phaseDist z x ≤ ε := ih.1
      nlinarith [nn z, nn (z - (μ : ℂ) • grad a (meas a x) z)]
    · change phaseDist (z - _) x ^ 2 ≤ q ^ (t+1) * phaseDist z0 x ^ 2
      rw [pow_succ q, mul_right_comm (q ^ t)]
      by_cases h : 0 ≤ q
      · exact hs.trans (by rw [mul_comm (q ^ t * _) q]; exact mul_le_mul_of_nonneg_left ih.2 h)
      · have hzero : phaseDist z0 x ^ 2 = 0 := by
          by_contra hn
          have := mul_neg_of_neg_of_pos (lt_of_not_ge h) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))
          linarith [step z0 hz0, sq_nonneg (phaseDist (z0 - (μ : ℂ) • grad a (meas a x) z0) x)]
        rw [hzero, mul_zero, zero_mul]
        exact hs.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) (sq_nonneg _))

end WirtingerFlow
