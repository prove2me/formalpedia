-- Prove2me | solution 1 for DynPricingCov.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:10:35.45314+00:00
-- url     : https://prove2.me/submissions/3fe63b67-9ead-4cb2-a0a0-cd55b05fd8a4

import Mathlib
import Definitions.hex_e4.hex_b5.Def_SelfNormalizedProcess
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma

open Matrix

lemma dpc4_quad_le_one {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (hge : ∀ y : Fin d → ℝ, y ⬝ᵥ y ≤ y ⬝ᵥ V *ᵥ y) (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) :
    x ⬝ᵥ V⁻¹ *ᵥ x ≤ 1 := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  set y := V⁻¹ *ᵥ x with hy
  have hVy : V *ᵥ y = x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hxy : x ⬝ᵥ y = y ⬝ᵥ V *ᵥ y := by rw [dotProduct_comm, hVy]
  have h0 : 0 ≤ (x - y) ⬝ᵥ (x - y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x]; ring
  have := hge y
  linarith

theorem solution {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) (a : ℕ → Fin d → ℝ)
    (ha : ∀ t : ℕ, 1 ≤ t → Real.sqrt (a t ⬝ᵥ a t) ≤ 1) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
        a t ⬝ᵥ (BanditAlgorithm.regularizedDesignMatrix d lam (fun s (_ : Unit) => a s)
          (t - 1) ())⁻¹ *ᵥ a t ≤
      2 * d * Real.log ((lam * d + T) / (lam * d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hlam0 : 0 < lam := by linarith
  have hV₀ : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam0
  have hEPL := BanditAlgorithm.elliptical_potential_lemma (n := T) (L := 1) hd hV₀ a
    (fun t _ => ha (t + 1) (by omega))
  have hre : ∑ t ∈ Finset.Icc 1 T,
        a t ⬝ᵥ (BanditAlgorithm.regularizedDesignMatrix d lam (fun s (_ : Unit) => a s)
          (t - 1) ())⁻¹ *ᵥ a t =
      ∑ t ∈ Finset.range T, min 1 (a (t + 1) ⬝ᵥ
          (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ s ∈ Finset.range t,
            vecMulVec (a (s + 1)) (a (s + 1)))⁻¹ *ᵥ a (t + 1)) := by
    refine Finset.sum_nbij' (· - 1) (· + 1) (by intro t ht; simp at ht ⊢; omega)
      (by intro t ht; simp at ht ⊢; omega) (by intro t ht; simp at ht ⊢; omega)
      (by intro t ht; simp at ht ⊢) fun t ht => ?_
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by simp at ht; omega⟩
    simp only [Nat.add_sub_cancel, BanditAlgorithm.regularizedDesignMatrix]
    have hS : (∑ s ∈ Finset.range t, vecMulVec (a (s + 1)) (a (s + 1))).PosSemidef := by
      exact Matrix.posSemidef_sum _ fun s _ => by simpa using Matrix.posSemidef_vecMulVec_self_star (a (s + 1))
    refine (min_eq_right (dpc4_quad_le_one (hV₀.add_posSemidef hS) ?_ _ ?_)).symm
    · intro y
      have h1 := hS.dotProduct_mulVec_nonneg y
      have h2 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      simp only [star_trivial] at h1
      rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      nlinarith
    · have := ha (t + 1) (by omega)
      rwa [Real.sqrt_le_one] at this
  rw [hre]
  refine hEPL.1.trans (hEPL.2.trans (le_of_eq ?_))
  have hdet : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det = lam ^ d := by simp
  have htr : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = lam * d := by simp
  rw [hdet, htr, one_div, Real.pow_rpow_inv_natCast hlam0.le hd.ne', one_pow, mul_one,
    mul_comm (d : ℝ) lam]
