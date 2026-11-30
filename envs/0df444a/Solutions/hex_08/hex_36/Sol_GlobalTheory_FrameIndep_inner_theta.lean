-- Prove2me | solution 1 for GlobalTheory.FrameIndep.inner_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:52.294524+00:00
-- url     : https://prove2.me/submissions/671da267-b288-4e31-ad10-6cf0ec01ce77

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {ι : Type} [Fintype ι] {r : ℕ} (d : Fin r → ℝ) (hd : ∀ a, d a * d a = 1) (Y Z : WW ι r)
    (hY : ∀ t, IsSkew (Matrix.diagonal fun a => (d a : ℂ)) (blk Y t)) :
    ⟪cjW (fun _ => Matrix.diagonal fun a => (d a : ℂ)) (fun _ => Matrix.diagonal fun a => (d a : ℂ)) Y, Z⟫_ℝ =
      -(∑ t, (blk Y t * blk Z t).trace).re := by
  have key : ∀ t a b, (starRingEnd ℂ) ((d a : ℂ) * Y (t, a, b) * (d b : ℂ)) = -(Y (t, b, a)) := by
    intro t a b
    have h := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A a b) (hY t)
    simp only [IsSkew, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.map_apply, blk, Matrix.of_apply, Matrix.zero_apply] at h
    have hb : (d b : ℂ) * d b = 1 := by rw [← Complex.ofReal_mul, hd]; simp
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    linear_combination (d b : ℂ) * h - Y (t, b, a) * hb
  have hc : ∀ u w : ℂ, ⟪u, w⟫_ℝ = ((starRingEnd ℂ) u * w).re := fun u w => by
    rw [Complex.inner, mul_comm]
  have hs : ∑ i, (starRingEnd ℂ) (cjW (fun _ => Matrix.diagonal fun a => (d a : ℂ))
      (fun _ => Matrix.diagonal fun a => (d a : ℂ)) Y i) * Z i = -∑ t, (blk Y t * blk Z t).trace := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    have e : ∀ a b, (cjW (fun _ => Matrix.diagonal fun a => (d a : ℂ))
        (fun _ => Matrix.diagonal fun a => (d a : ℂ)) Y) (t, a, b) = (d a : ℂ) * Y (t, a, b) * (d b : ℂ) := by
      intro a b
      simp [cjW, blk, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [e, key, Matrix.trace, Matrix.diag, Matrix.mul_apply, blk, Matrix.of_apply,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [PiLp.inner_apply]
  simp only [hc]
  rw [← Complex.re_sum, hs, Complex.neg_re]
end GlobalTheory.FrameIndep
