-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_frequencyMass
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:10:02.547522+00:00
-- url     : https://prove2.me/submissions/0d869ba2-cb23-4062-8914-b59e9b5eddff

import Definitions.hex_80.hex_cd.Def_GL2QFT_Circuits_ShorFourierSampling

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.ShorSampling

namespace ShorCharacterSum

variable {N : ℕ} [NeZero N]

-- The rewrite to the standard additive character is also used in the mission's
-- accepted cyclic QFT proof, submission b47e5973-0166-4924-8e3f-8bd869a34a12.
private lemma matrix_entry (x y : ZMod N) :
    qftModMat N y x = FieldData.isqrt N * ZMod.stdAddChar (x * y) := by
  have he := ZMod.toCircle_natCast (N := N) (x.val * y.val)
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at he
  simp only [qftModMat, Matrix.of_apply, Nat.cast_mul, ZMod.stdAddChar_apply, he]

private lemma scale_squared (N : ℕ) [NeZero N] : FieldData.isqrt N ^ 2 = (N : ℂ)⁻¹ := by
  have hn : (0 : ℝ) ≤ N := by positivity
  simp only [FieldData.isqrt, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hn,
    Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma amplitude (d u v t : ZMod N) :
    FieldData.isqrt N ^ 2 * ∑ b : ZMod N, qftModMat N u (t - d * b) * qftModMat N v b =
      if v = u * d then (N : ℂ)⁻¹ * ZMod.stdAddChar (t * u) else 0 := by
  have term (b : ZMod N) :
      qftModMat N u (t - d * b) * qftModMat N v b =
        (FieldData.isqrt N ^ 2 * ZMod.stdAddChar (t * u)) * ZMod.stdAddChar ((v - u * d) * b) := by
    rw [matrix_entry, matrix_entry]
    have he : (t - d * b) * u + b * v = t * u + (v - u * d) * b := by ring
    have hc := congrArg (ZMod.stdAddChar (N := N)) he
    simp only [AddChar.map_add_eq_mul] at hc
    calc
      _ = FieldData.isqrt N ^ 2 *
          (ZMod.stdAddChar ((t - d * b) * u) * ZMod.stdAddChar (b * v)) := by ring
      _ = _ := by rw [hc]; ring
  simp_rw [term]
  rw [← Finset.mul_sum]
  split_ifs with h
  · subst v
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp [scale_squared, hn, mul_right_comm]
  · have hs : ∑ b : ZMod N, ZMod.stdAddChar ((v - u * d) * b) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr h))
    simp [hs]

theorem mass (d u v : ZMod N) :
    frequencyMass d u v = if v = u * d then (N : ℝ)⁻¹ else 0 := by
  unfold frequencyMass
  simp_rw [amplitude]
  split_ifs with h
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp [ZMod.stdAddChar_apply, Circle.norm_coe, pow_two, hn]
  · simp

end ShorCharacterSum

theorem solution (N : ℕ) [NeZero N] (d u v : ZMod N) :
    frequencyMass d u v = if v = u * d then (N : ℝ)⁻¹ else 0 :=
  ShorCharacterSum.mass d u v
