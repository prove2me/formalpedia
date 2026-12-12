-- Prove2me | solution 1 for SelfTestG5.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:27:43.060566+00:00
-- url     : https://prove2.me/submissions/2f9d9087-ef11-453a-b41b-e6fc3c4e06ad

import Mathlib

open Matrix
open scoped Kronecker

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (h ϕ : H) (JA R R' C D' : H →L[ℂ] H)
    (hJA : IsSelfAdjoint JA ∧ JA * JA = 1) (hR : IsSelfAdjoint R ∧ R * R = 1)
    (hR' : IsSelfAdjoint R' ∧ R' * R' = 1) (hC : IsSelfAdjoint C ∧ C * C = 1)
    (hD' : IsSelfAdjoint D' ∧ D' * D' = 1)
    (hJC : Commute JA C) (hJD : Commute JA D') (hRC : Commute R C) (hRD : Commute R D')
    (hR'C : Commute R' C) (hR'D : Commute R' D') (a b : ℝ)
    (hb : ‖JA (-h + ϕ) - (h + ϕ)‖ ≤ b)
    (h1 : ‖(R - C) (-h + ϕ)‖ ≤ a) (h2 : ‖(R' - C) (-h + ϕ)‖ ≤ a)
    (h3 : ‖(R + D') (h + ϕ)‖ ≤ a) (h4 : ‖(R' - D') (-h + ϕ)‖ ≤ a) :
    ‖R (C ϕ) + h‖ ≤ 2 * a + b := by
  have iso : ∀ S : H →L[ℂ] H, IsSelfAdjoint S ∧ S * S = 1 → ∀ x, ‖S x‖ = ‖x‖ := by
    intro S ⟨hs, hss⟩ x
    have e : ∀ x, S (S x) = x := fun x => by
      have := congrArg (fun T : H →L[ℂ] H => T x) hss
      simpa using this
    have h1 : inner ℂ (S x) (S x) = inner ℂ x x := by
      have := ContinuousLinearMap.adjoint_inner_left S x (S x)
      have hadj : ContinuousLinearMap.adjoint S = S := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact hs.star_eq
      rw [hadj, e] at this
      exact this.symm
    have e1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S x)
    have e2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
    rw [h1] at e1
    have h2 := e1.symm.trans e2
    have h3 : ‖S x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  have inv : ∀ S : H →L[ℂ] H, S * S = 1 → ∀ x, S (S x) = x := fun S hss x => by
    have := congrArg (fun T : H →L[ℂ] H => T x) hss
    simpa using this
  have cm : ∀ S T : H →L[ℂ] H, Commute S T → ∀ x, S (T x) = T (S x) := fun S T hST x => by
    have := congrArg (fun U : H →L[ℂ] H => U x) hST.eq
    simpa using this
  set zm := -h + ϕ with hzm
  set zp := h + ϕ with hzp
  have E1 : ‖R (C zm) - zm‖ ≤ a := by
    have : R (C zm) - zm = -(R ((R - C) zm)) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub, inv R hR.2]; abel
    rw [this, norm_neg, iso R hR]; exact h1
  have hDC : ‖D' zm - C zm‖ ≤ 2 * a := by
    have : D' zm - C zm = (R' - C) zm - (R' - D') zm := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [this]
    calc _ ≤ ‖(R' - C) zm‖ + ‖(R' - D') zm‖ := norm_sub_le _ _
      _ ≤ 2 * a := by linarith
  have hA : ‖R (C zp) + C (D' zp)‖ ≤ a := by
    rw [cm R C hRC]
    have : C (R zp) + C (D' zp) = C ((R + D') zp) := by simp
    rw [this, iso C hC]; exact h3
  have hB : ‖C (D' zp) - C (D' (JA zm))‖ ≤ b := by
    rw [← map_sub, ← map_sub, iso C hC, iso D' hD', norm_sub_rev]; exact hb
  have hCC : ‖C (D' (JA zm)) - JA zm‖ ≤ 2 * a := by
    have : C (D' (JA zm)) - JA zm = JA (C (D' zm - C zm)) := by
      rw [← cm JA D' hJD, ← cm JA C hJC]
      simp only [map_sub, inv C hC.2]
    rw [this, iso JA hJA, iso C hC]; exact hDC
  have E2 : ‖R (C zp) + zp‖ ≤ 3 * a + 2 * b := by
    have : R (C zp) + zp = (R (C zp) + C (D' zp)) - (C (D' zp) - C (D' (JA zm)))
        - (C (D' (JA zm)) - JA zm) - (JA zm - zp) := by abel
    rw [this]
    have hb' : ‖JA zm - zp‖ ≤ b := hb
    calc _ ≤ ‖(R (C zp) + C (D' zp)) - (C (D' zp) - C (D' (JA zm)))
        - (C (D' (JA zm)) - JA zm)‖ + ‖JA zm - zp‖ := norm_sub_le _ _
      _ ≤ ‖(R (C zp) + C (D' zp)) - (C (D' zp) - C (D' (JA zm)))‖
          + ‖C (D' (JA zm)) - JA zm‖ + ‖JA zm - zp‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (‖R (C zp) + C (D' zp)‖ + ‖C (D' zp) - C (D' (JA zm))‖)
          + ‖C (D' (JA zm)) - JA zm‖ + ‖JA zm - zp‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 3 * a + 2 * b := by linarith
  have key : (2 : ℂ) • (R (C ϕ) + h) = (R (C zm) - zm) + (R (C zp) + zp) := by
    simp only [hzm, hzp, map_add, map_neg]
    module
  have : ‖(2 : ℂ) • (R (C ϕ) + h)‖ ≤ 4 * a + 2 * b := by
    rw [key]
    calc _ ≤ ‖R (C zm) - zm‖ + ‖R (C zp) + zp‖ := norm_add_le _ _
      _ ≤ 4 * a + 2 * b := by linarith
  rw [norm_smul] at this
  simp at this
  linarith
