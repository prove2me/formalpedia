-- Prove2me | Definitions.hex_53.hex_00.Def_EulerChunk3641_010bb_b
-- name    : EulerChunk3641_010bb_b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T18:52:39.974347+00:00
-- url     : https://prove2.me/theorems/53005eb7-8a79-5400-9625-a316570a9b9e
-- statement:
--   Chunk 010bb_b (split piece 2/6 of 010bb) of the modular Lean proof of finite-time Euler blowup on $\mathbb{R}^3$ (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace level; depends on the now-PUBLISHED 010bb_a piece. See handoffs/euler/010bb_b/metadata.json.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane); split lane wave6/euler7 STAGED-VERIFIED, sandbox lake build OK 7.1s; see handoffs/euler/010bb_b/metadata.json and POST-SEQUENCE.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
import Definitions.hex_b3.hex_ba.Def_EulerChunk3641_009c
import Definitions.hex_19.hex_bc.Def_EulerChunk3641_009d2
import Definitions.hex_2a.hex_af.Def_EulerChunk3641_009dx
import Definitions.hex_a6.hex_d1.Def_EulerChunk3641_009e
import Definitions.hex_13.hex_dc.Def_EulerChunk3641_009f
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_ee.hex_91.Def_EulerChunk3641_010a
import Definitions.hex_21.hex_44.Def_EulerChunk3641_010bz
import Definitions.hex_d2.hex_89.Def_EulerChunk3641_010ba
import Definitions.hex_e1.hex_b0.Def_EulerChunk3641_010bb_a

section EulerChunkUnit

/-!
# The actual inverse estimate at a fixed Sobolev order

Differentiate the genuine equation once at each of finitely many base
indices. The resulting constant is a fixed polynomial recursion in the
ordinary inverse norm and the finite coefficient-jet bound. It does not
depend on any external derivative order or factorial shift.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

/-- A fixed finite recursion of polynomial base-order inverse constants. -/
def sobolevInverseCost (I B : ℝ) : ℕ → ℝ
  | 0 => I
  | q+1 => I+sobolevInverseCost I B q+(2 : ℝ)^q*B*(sobolevInverseCost I B q)^2

theorem sobolevInverseCost_nonneg (I B : ℝ) (hI : 0 ≤ I) (hB : 0 ≤ B) (q : ℕ) :
    0 ≤ sobolevInverseCost I B q := by
  induction q with
  | zero => exact hI
  | succ q ih => simp only [sobolevInverseCost]; positivity

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Fixed-order Sobolev boundedness of an actual inverse equation.
Every derivative is an ordinary derivative of the original smooth functions. -/
theorem baseSize_inverse_bound (directions : ι → P)
    (A : P → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) (x : P)
    (inverse : E →L[ℝ] E) (hleft : ∀ v, inverse (A x v) = v)
    (I B : ℝ) (hinv : ‖inverse‖ ≤ I) :
    ∀ (q : ℕ) (u f : P → E), ContDiff ℝ ∞ u → ContDiff ℝ ∞ f →
      (∀ y, A y (u y) = f y) → baseSize directions q A x ≤ B →
      baseSize directions q u x ≤ sobolevInverseCost I B q*baseSize directions q f x := by
  have hI : 0 ≤ I := (norm_nonneg inverse).trans hinv
  intro q
  induction q with
  | zero =>
    intro u f _ _ heq _
    rw [baseSize_zero, baseSize_zero, sobolevInverseCost]
    have he : u x = inverse (f x) := by rw [← heq x, hleft]
    rw [he]
    exact (inverse.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  | succ q ih =>
    intro u f hu hf heq hAb
    have hB : 0 ≤ B := (baseSize_nonneg directions (q+1) A x).trans hAb
    let C := sobolevInverseCost I B q
    let N := baseSize directions (q+1) f x
    have hC : 0 ≤ C := sobolevInverseCost_nonneg I B hI hB q
    have hN : 0 ≤ N := baseSize_nonneg directions (q+1) f x
    have hAbq : baseSize directions q A x ≤ B :=
      (baseSize_mono directions A x (Nat.le_succ q)).trans hAb
    have huq : baseSize directions q u x ≤ C*N :=
      (ih u f hu hf heq hAbq).trans
        (mul_le_mul_of_nonneg_left (baseSize_mono directions f x (Nat.le_succ q)) hC)
    have hzero : ‖u x‖ ≤ I*N := by
      have he : u x = inverse (f x) := by rw [← heq x, hleft]
      rw [he]
      exact (inverse.le_opNorm (f x)).trans
        (mul_le_mul hinv (norm_le_baseSize directions (q+1) f x) (norm_nonneg _) hI)
    have hdf : (∑ i, baseSize directions q (directional directions f i) x) ≤ N := by
      have h := baseSize_succ directions q f hf x
      change baseSize directions (q+1) f x = _ at h
      dsimp only [N]
      linarith [norm_nonneg (f x)]
    have hdA : (∑ i, baseSize directions q (directional directions A i) x) ≤ B := by
      have h := baseSize_succ directions q A hA x
      linarith [norm_nonneg (A x)]
    have hdi (i : ι) : baseSize directions q (directional directions u i) x ≤
        C*(baseSize directions q (directional directions f i) x+
          (2 : ℝ)^q*baseSize directions q (directional directions A i) x*baseSize directions q u x) := by
      let fᵢ := directional directions f i-fun y => directional directions A i y (u y)
      have hfᵢ : ContDiff ℝ ∞ fᵢ := (directional_contDiff directions f hf i).sub
        ((directional_contDiff directions A hA i).clm_apply hu)
      have heqᵢ (y : P) : A y (directional directions u i y) = fᵢ y := by
        change A y (directional directions u i y) =
          directional directions f i y-directional directions A i y (u y)
        apply eq_sub_iff_add_eq.mpr
        have hd := congrFun (directional_bilinear directions
          ((ContinuousLinearMap.apply ℝ E).flip) A u hA hu i) y
        have he := congrArg (fun g : P → E => directional directions g i y) (funext heq)
        exact hd.symm.trans he
      have h := ih (directional directions u i) fᵢ (directional_contDiff directions u hu i) hfᵢ heqᵢ hAbq
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact (baseSize_sub_le directions q (directional directions f i)
        (fun y => directional directions A i y (u y)) (directional_contDiff directions f hf i)
        ((directional_contDiff directions A hA i).clm_apply hu) x).trans
        (add_le_add le_rfl (baseSize_clm_apply_le directions q (directional directions A i) u
          (directional_contDiff directions A hA i) hu x))
    have hsum : (∑ i, baseSize directions q (directional directions u i) x) ≤
        C*(N+(2 : ℝ)^q*B*(C*N)) := by
      calc
        _ ≤ ∑ i, C*(baseSize directions q (directional directions f i) x+
            (2 : ℝ)^q*baseSize directions q (directional directions A i) x*baseSize directions q u x) :=
          sum_le_sum (fun i _ => hdi i)
        _ = C*((∑ i, baseSize directions q (directional directions f i) x)+
            (2 : ℝ)^q*(∑ i, baseSize directions q (directional directions A i) x)*baseSize directions q u x) := by
          simp only [← mul_sum, sum_add_distrib, ← sum_mul]
        _ ≤ C*(N+(2 : ℝ)^q*B*(C*N)) := by
          gcongr
          exact baseSize_nonneg directions q u x
    rw [baseSize_succ directions q u hu x]
    calc
      _ ≤ I*N+C*(N+(2 : ℝ)^q*B*(C*N)) := add_le_add hzero hsum
      _ = sobolevInverseCost I B (q+1)*baseSize directions (q+1) f x := by
        simp only [sobolevInverseCost, C, N]
        ring

end EulerParameterWordGevrey
end
end EulerChunkUnit


