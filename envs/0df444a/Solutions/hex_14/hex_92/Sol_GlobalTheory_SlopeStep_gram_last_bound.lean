-- Prove2me | solution 1 for GlobalTheory.SlopeStep.gram_last_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:24.450102+00:00
-- url     : https://prove2.me/submissions/26bd6002-6b01-4e8e-aeb0-9b17a4b91a98

import Mathlib
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_a1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLemmaSmallVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SlopeStep
namespace GlobalTheory.SlopeStep
theorem _root_.solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (v : Fin (n + 1) → V)
    (hli : LinearIndependent K v) (φ : Fin (n + 1) → ℂ) (hφ : ∀ a : Fin n, φ a.castSucc = 0)
    (B : ℝ)
    (hB : ∀ c : Fin (n + 1) → ℂ, ‖∑ a, c a * φ a‖ ^ 2 ≤
      B ^ 2 * (∑ a, ∑ b, starRingEnd ℂ (c a) * c b * h.form σ (v a) (v b)).re) :
    ‖φ (Fin.last n)‖ ^ 2 * (h.gram σ (fun a : Fin n => v a.castSucc)).det.re ≤
      B ^ 2 * (h.gram σ v).det.re := by
  set M := h.gram σ v with hM
  set c : Fin (n + 1) → ℂ := fun a => M.adjugate a (Fin.last n) with hc
  have hMc : ∀ a, ∑ b, M a b * c b = if a = Fin.last n then M.det else 0 := by
    intro a
    have := congrFun (congrFun (Matrix.mul_adjugate M) a) (Fin.last n)
    rw [Matrix.mul_apply] at this
    rw [this]
    simp [Matrix.one_apply]
  have hclast : c (Fin.last n) = (h.gram σ (fun a : Fin n => v a.castSucc)).det := by
    rw [hc]
    simp only
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_last]
    rfl
  set D := (h.gram σ (fun a : Fin n => v a.castSucc)).det with hDdef
  have hG : 0 < D := (h.posDef σ n (fun a : Fin n => v a.castSucc)
    (hli.comp _ (Fin.castSucc_injective n))).det_pos
  rw [Complex.pos_iff] at hG
  have hq : (∑ a, ∑ b, starRingEnd ℂ (c a) * c b * h.form σ (v a) (v b)) =
      starRingEnd ℂ (c (Fin.last n)) * M.det := by
    have : ∀ a, ∑ b, starRingEnd ℂ (c a) * c b * h.form σ (v a) (v b) =
        starRingEnd ℂ (c a) * (if a = Fin.last n then M.det else 0) := by
      intro a
      rw [← hMc a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [hM, HermFam.gram]
      ring
    simp_rw [this]
    simp
  have hl : ∑ a, c a * φ a = c (Fin.last n) * φ (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    simp [hφ]
  have key := hB c
  rw [hl, hq, hclast] at key
  have hn : ‖D * φ (Fin.last n)‖ ^ 2 = D.re ^ 2 * ‖φ (Fin.last n)‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply, ← hG.2]
    ring
  have hr : (starRingEnd ℂ D * M.det).re = D.re * M.det.re := by
    simp [Complex.mul_re, ← hG.2]
  rw [hn, hr] at key
  have hpos := hG.1
  nlinarith [key, hpos]
end GlobalTheory.SlopeStep
