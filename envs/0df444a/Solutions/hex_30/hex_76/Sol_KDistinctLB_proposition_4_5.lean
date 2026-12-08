-- Prove2me | solution 1 for KDistinctLB.proposition_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T15:31:05.255311+00:00
-- url     : https://prove2.me/submissions/6b3d2ad4-7b05-4b5c-a2d0-856ca6792284

import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Mathlib

open Classical

namespace KDistinctLB

/-- Proposition 4.5 of arXiv:2604.05133v2 (transfer operator on Fourier states). -/
theorem kd_prop45 {n q : ℕ} [NeZero q] {M R : Type*} [Fintype M]
    [Fintype R] (part : M → Setoid (Fin n)) (pM : M → ℝ) (correct : M → R → Prop) (μ : M)
    (hμ : 0 < pM μ) (σ : Inp n q) :
    app ((relaxedProblem (q := q) part pM correct).UpsT μ) (fourier σ) =
      relaxedFourier part μ (tauOf (part μ) σ) := by
  ext ⟨μ', z⟩
  simp only [app, relaxedFourier, relaxedProblem, fourier]
  simp only [Matrix.mulVec, dotProduct, HiddenProblem.UpsT, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  by_cases h : μ' = μ
  · subst h
    have hT : (relaxedProblem (q := q) part pM correct).typeProb μ' = pM μ' := by
      simp only [HiddenProblem.typeProb, relaxedProblem]
      rw [Fintype.sum_sigma, Finset.sum_eq_single μ']
      · simp only [if_true, numBlocks]
        rw [Finset.sum_congr rfl fun x _ =>
          (rfl : _ = pM μ' / (q : ℝ) ^ Fintype.card (Quotient (part μ')))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
        have : (0 : ℝ) < (q : ℝ) ^ Fintype.card (Quotient (part μ')) := by
          have := NeZero.pos q; positivity
        push_cast; field_simp
      · intro b _ hb
        exact Finset.sum_eq_zero fun x _ => if_neg hb
      · intro hn; exact absurd (Finset.mem_univ _) hn
    simp only [relaxedProblem] at hT
    have hE : ∑ i, σ i * liftZ (part μ') z i = ∑ b, tauOf (part μ') σ b * z b := by
      simp only [tauOf, blockSet, Finset.sum_mul, liftZ]
      rw [← Finset.sum_fiberwise Finset.univ (blk (part μ')) (fun i => σ i * z (blk (part μ') i))]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    have hq : (0 : ℝ) < q := by have := NeZero.pos q; exact_mod_cast this
    have hr : √((q : ℝ) ^ n * (pM μ' / (q : ℝ) ^ numBlocks (part μ')) / pM μ') * (√((q : ℝ) ^ n))⁻¹
        = (√((q : ℝ) ^ numBlocks (part μ')))⁻¹ := by
      have h1 : (q : ℝ) ^ n * (pM μ' / (q : ℝ) ^ numBlocks (part μ')) / pM μ'
          = (q : ℝ) ^ n / (q : ℝ) ^ numBlocks (part μ') := by
        field_simp
      have h2 : √((q : ℝ) ^ n) ≠ 0 := by positivity
      rw [h1, Real.sqrt_div (by positivity)]
      field_simp
    simp only [Sigma.mk.inj_iff, heq_iff_eq, true_and, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, hT, hE]
    rw [← mul_assoc]
    congr 1
    rw [← hr]; push_cast; rfl
  · simp [h]

end KDistinctLB

theorem solution {n q : ℕ} [NeZero q] {M R : Type*} [Fintype M]
    [Fintype R] (part : M → Setoid (Fin n)) (pM : M → ℝ) (correct : M → R → Prop) (μ : M)
    (hμ : 0 < pM μ) (σ : KDistinctLB.Inp n q) :
    KDistinctLB.app ((KDistinctLB.relaxedProblem (q := q) part pM correct).UpsT μ)
        (KDistinctLB.fourier σ) =
      KDistinctLB.relaxedFourier part μ (KDistinctLB.tauOf (part μ) σ) :=
  KDistinctLB.kd_prop45 part pM correct μ hμ σ
