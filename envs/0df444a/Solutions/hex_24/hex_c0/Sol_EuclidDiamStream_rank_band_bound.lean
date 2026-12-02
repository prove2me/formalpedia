-- Prove2me | solution 1 for EuclidDiamStream.rank_band_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:34:02.976422+00:00
-- url     : https://prove2.me/submissions/c96927dd-68c3-47af-8343-b98ccede5d74
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_8e.hex_44.Thm_EuclidDiamStream_lemma_3_5

section
open scoped Matrix.Norms.L2Operator

namespace EuclidDiamStream.Dev.RankBand

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma core (B M : Matrix n n ℝ) :
    ∑ x, ∑ z, B x z * M z x ≤
      Real.sqrt B.rank * Real.sqrt (∑ x, ∑ z, B x z ^ 2) * ‖M‖ := by
  classical
  let col : n → EuclideanSpace ℝ n := fun z => WithLp.toLp 2 (fun x => B x z)
  let W : Submodule ℝ (EuclideanSpace ℝ n) := Submodule.span ℝ (Set.range col)
  have hW : Module.finrank ℝ W ≤ B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : W = (Submodule.span ℝ (Set.range B.col)).map
        (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [this]
    exact le_of_eq (LinearEquiv.finrank_map_eq _ _)
  let b := stdOrthonormalBasis ℝ W
  let u : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ n := fun k => (b k : EuclideanSpace ℝ n)
  let c : Fin (Module.finrank ℝ W) → n → ℝ := fun k z => inner ℝ (u k) (col z)
  have hu : ∀ k, ‖u k‖ = 1 := fun k => by
    show ‖(b k : EuclideanSpace ℝ n)‖ = 1
    exact b.orthonormal.1 k
  have hmem : ∀ z, col z ∈ W := fun z => Submodule.subset_span ⟨z, rfl⟩
  have hrec : ∀ x z, B x z = ∑ k, c k z * u k x := by
    intro x z
    have h := b.sum_repr' ⟨col z, hmem z⟩
    have h2 : col z = ∑ k, inner ℝ (u k) (col z) • u k := by
      have := congrArg (fun w : W => (w : EuclideanSpace ℝ n)) h
      simpa [u, c] using this.symm
    have h3 := congrArg (fun w : EuclideanSpace ℝ n => w x) h2
    simpa [col, c] using h3
  have hpars : ∀ z, ∑ k, c k z ^ 2 = ∑ x, B x z ^ 2 := by
    intro z
    have h := b.sum_sq_norm_inner_right ⟨col z, hmem z⟩
    have e : ‖(⟨col z, hmem z⟩ : W)‖ = ‖col z‖ := rfl
    rw [e] at h
    have h1 : ∑ k, c k z ^ 2 = ‖col z‖ ^ 2 := by
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [c, u]
    rw [h1, EuclideanSpace.norm_sq_eq]
    simp [col]
  -- rewriting the sum
  set Mu : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ n :=
    fun k => (EuclideanSpace.equiv n ℝ).symm (M.mulVec (u k)) with hMu
  have hMu_norm : ∀ k, ‖Mu k‖ ≤ ‖M‖ := fun k => by
    have := Matrix.l2_opNorm_mulVec M (u k)
    rw [hu k, mul_one] at this
    exact this
  let cE : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ n := fun k => WithLp.toLp 2 (c k)
  have hsum : ∑ x, ∑ z, B x z * M z x =
      ∑ k, inner ℝ (Mu k) (cE k) := by
    have : ∀ k, inner ℝ (Mu k) (cE k) = ∑ z, c k z * ∑ x, M z x * u k x := by
      intro k
      simp only [Mu, cE, PiLp.inner_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : (M.mulVec (u k).ofLp) z = ∑ x, M z x * (u k).ofLp x := rfl
      rw [RCLike.inner_apply, conj_trivial]
      exact congrArg (c k z * ·) this
    simp_rw [this]
    simp_rw [hrec, Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ z, ∑ x, ∑ k, c k z * (u k).ofLp x * M z x := Finset.sum_comm
      _ = ∑ z, ∑ k, ∑ x, c k z * (u k).ofLp x * M z x :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ k, ∑ z, ∑ x, c k z * (u k).ofLp x * M z x := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun x _ => ?_
          ring
  rw [hsum]
  have h1 : ∀ k, inner ℝ (Mu k) (cE k) ≤ ‖cE k‖ * ‖M‖ := fun k =>
    calc inner ℝ (Mu k) (cE k) ≤ ‖Mu k‖ * ‖cE k‖ := real_inner_le_norm _ _
      _ ≤ ‖M‖ * ‖cE k‖ := by gcongr; exact hMu_norm k
      _ = _ := mul_comm _ _
  have h2 : ∑ k, ‖cE k‖ ^ 2 = ∑ x, ∑ z, B x z ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ k, ‖cE k‖ ^ 2 = ∑ z, c k z ^ 2 := fun k => by
      rw [EuclideanSpace.norm_sq_eq]; simp [cE]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact hpars z
  have h3 : ∑ k, ‖cE k‖ ≤ Real.sqrt (Module.finrank ℝ W) * Real.sqrt (∑ k, ‖cE k‖ ^ 2) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin (Module.finrank ℝ W) => (1:ℝ))
      (fun k => ‖cE k‖)
    simpa using this
  calc ∑ k, inner ℝ (Mu k) (cE k) ≤ ∑ k, ‖cE k‖ * ‖M‖ := Finset.sum_le_sum fun k _ => h1 k
    _ = (∑ k, ‖cE k‖) * ‖M‖ := by rw [Finset.sum_mul]
    _ ≤ (Real.sqrt (Module.finrank ℝ W) * Real.sqrt (∑ k, ‖cE k‖ ^ 2)) * ‖M‖ := by gcongr
    _ ≤ _ := by
      rw [h2]
      gcongr

end EuclidDiamStream.Dev.RankBand

open scoped Matrix.Norms.L2Operator in
theorem EuclidDiamStream.chk_rank_band_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) (d τ s : ℕ)
    (f : EuclidDiamStream.Cube d → (Fin s → ℝ))
    (hf : EuclidDiamStream.IsBallSubspaceEvading δ τ f)
    (M : Matrix (EuclidDiamStream.Cube d) (EuclidDiamStream.Cube d) ℝ)
    (hM : ∀ x z, τ < EuclidDiamStream.ham x z → M z x = 1) :
    Real.sqrt (1 - 2 * δ) / 2 * 2 ^ d ≤ (s : ℝ) ^ 2 * ‖M‖ := by
  classical
  obtain ⟨B, hB01, hrank, hB0, hF⟩ := EuclidDiamStream.lemma_3_5 δ hδ hδ' d τ s f hf
  have h4 : (0:ℝ) < 4 ^ d := by positivity
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      subst h
      unfold EuclidDiamStream.IsBallSubspaceEvading at hf
      have : ((Finset.univ : Finset (EuclidDiamStream.Cube d × EuclidDiamStream.Cube d)).filter
          (fun p => f p.2 ∉ Submodule.span ℝ
            (f '' (↑(EuclidDiamStream.hamBall p.1 τ) : Set (EuclidDiamStream.Cube d))))) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p _
        simp only [not_not]
        have : f p.2 = 0 := Subsingleton.elim _ _
        rw [this]; exact Submodule.zero_mem _
      rw [this] at hf
      simp at hf
      nlinarith
    · exact h
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  set F2 := ∑ x, ∑ z, B x z ^ 2 with hF2
  have hF2pos : 0 < F2 := by
    refine lt_of_lt_of_le ?_ hF
    have : 0 < 1 - 2 * δ := by linarith
    positivity
  have step1 : F2 ≤ ∑ x, ∑ z, B x z * M z x := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    by_cases h : EuclidDiamStream.ham x z ≤ τ
    · rw [hB0 x z h]; simp
    · rw [hM x z (by omega)]
      have := hB01 x z
      nlinarith
  have step2 := EuclidDiamStream.Dev.RankBand.core B M
  have hr : Real.sqrt (B.rank : ℝ) ≤ s := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast hrank
  have hq := Real.sqrt_pos.2 hF2pos
  have hqq : Real.sqrt F2 ^ 2 = F2 := Real.sq_sqrt hF2pos.le
  have step3 : Real.sqrt F2 ≤ s * ‖M‖ := by
    have : Real.sqrt F2 * Real.sqrt F2 ≤ (s * Real.sqrt F2 * ‖M‖) := by
      calc _ = F2 := by rw [← sq]; exact hqq
        _ ≤ _ := step1
        _ ≤ _ := step2
        _ ≤ _ := by gcongr
    nlinarith
  have step4 : F2 ≤ (s * ‖M‖) ^ 2 := by
    rw [← hqq]; gcongr
  have step5 : (Real.sqrt (1 - 2 * δ) / 2 * 2 ^ d) ^ 2 ≤ ((s : ℝ) ^ 2 * ‖M‖) ^ 2 := by
    have h1 : (Real.sqrt (1 - 2 * δ) / 2 * 2 ^ d) ^ 2 = (1 - 2 * δ) * 4 ^ d / 4 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm d 2, pow_mul]
      norm_num; ring
    rw [h1]
    have h2 : (1 - 2 * δ) * 4 ^ d / 4 ≤ (s:ℝ)^2 * F2 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
      rw [div_le_iff₀ (by positivity)] at hF
      nlinarith
    calc _ ≤ (s:ℝ)^2 * F2 := h2
      _ ≤ (s:ℝ)^2 * (s * ‖M‖) ^ 2 := by gcongr
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 step5
end
theorem solution : type_of% @EuclidDiamStream.chk_rank_band_bound := @EuclidDiamStream.chk_rank_band_bound
