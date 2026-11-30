-- Prove2me | solution 1 for NullConeNonlinearClock.sharp_seed_clock_boost_response
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T05:14:56.104052+00:00
-- url     : https://prove2.me/submissions/fa9ad9c5-2bd2-4d72-8753-7ad97ef20a90

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped InnerProductSpace

/-- On a sharp-area seed, the rephased boost response and its mixed signal depend
only on components orthogonal to the seed area. Clock rejection therefore enters
the lower bound only through those components of the two source vectors. -/
theorem solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P S : Submodule ℂ H) [P.HasOrthogonalProjection] [S.HasOrthogonalProjection]
    (W : H ≃ₗᵢ[ℂ] H) (X Y : H →L[ℂ] H) (ψ : H)
    (sharp : ψ ∈ S) (boostFixed : ∀ v ∈ S, W v = v)
    (clockBoost : ∀ v, P.starProjection (W v) = W (P.starProjection v))
    (areaClock : ∀ v, S.starProjection (P.starProjection v) =
      P.starProjection (S.starProjection v))
    (xSymm : ∀ u v, inner ℂ (X u) v = inner ℂ u (X v))
    (ySymm : ∀ u v, inner ℂ (Y u) v = inner ℂ u (Y v))
    (yNorm : ‖Y ψ‖ ≤ 1) (leading eC bX bY : ℝ) :
    let Δ := fun v => W (X (W.symm v)) - X v
    let x := Sᗮ.starProjection (X ψ)
    let y := Sᗮ.starProjection (Y ψ)
    |(inner ℂ ψ (Y (Δ ψ) - Δ (Y ψ))).im - leading| ≤ eC →
    ‖Pᗮ.starProjection x‖ ≤ bX →
    ‖Pᗮ.starProjection y‖ ≤ bY →
    Δ ψ = W x - x ∧
      inner ℂ (Y ψ) (Δ ψ) = inner ℂ y (Δ ψ) ∧
      P.starProjection (Δ ψ) ∈ Sᗮ ∧
      max 0 ((|leading| - eC) / 2 - 2 * bX * bY) ≤ ‖P.starProjection (Δ ψ)‖ := by
  intro Δ x y hError xBound yBound
  have hSeedInv : W.symm ψ = ψ := by
    apply W.injective
    simpa only [W.apply_symm_apply] using (boostFixed ψ sharp).symm
  have hDifference : Δ ψ = W (X ψ) - X ψ := by
    change W (X (W.symm ψ)) - X ψ = _
    rw [hSeedInv]
  have hSplitX : S.starProjection (X ψ) + x = X ψ :=
    S.starProjection_add_starProjection_orthogonal (X ψ)
  have hCancel : Δ ψ = W x - x := by
    calc
      Δ ψ = W (X ψ) - X ψ := hDifference
      _ = W (S.starProjection (X ψ) + x) - (S.starProjection (X ψ) + x) := by rw [hSplitX]
      _ = W x - x := by
        rw [map_add, boostFixed _ (S.starProjection_apply_mem _)]
        abel
  have hOff : Δ ψ ∈ Sᗮ := by
    refine (S.mem_orthogonal _).2 (fun v hv => ?_)
    have hInner : inner ℂ v (W (X ψ)) = inner ℂ v (X ψ) := by
      calc
        _ = inner ℂ (W v) (W (X ψ)) := by rw [boostFixed v hv]
        _ = _ := W.inner_map_map v (X ψ)
    rw [hDifference, inner_sub_right, hInner, sub_self]
  have hMixed : inner ℂ (Y ψ) (Δ ψ) = inner ℂ y (Δ ψ) := by
    calc
      _ = inner ℂ (S.starProjection (Y ψ) + y) (Δ ψ) := by
        rw [show S.starProjection (Y ψ) + y = Y ψ from
          S.starProjection_add_starProjection_orthogonal (Y ψ)]
      _ = _ := by
        rw [inner_add_left, (S.mem_orthogonal _).1 hOff _ (S.starProjection_apply_mem _),
          zero_add]
  have hAdmitted : P.starProjection (Δ ψ) ∈ Sᗮ := by
    apply (S.starProjection_apply_eq_zero_iff).1
    rw [areaClock, (S.starProjection_apply_eq_zero_iff).2 hOff, map_zero]
  refine ⟨hCancel, hMixed, hAdmitted, ?_⟩
  have hDeltaSymm (u v : H) : inner ℂ (Δ u) v = inner ℂ u (Δ v) := by
    have hBoostSymm : inner ℂ (W (X (W.symm u))) v =
        inner ℂ u (W (X (W.symm v))) := by
      calc
        _ = inner ℂ (X (W.symm u)) (W.symm v) := W.inner_map_eq_flip _ _
        _ = inner ℂ (W.symm u) (X (W.symm v)) := xSymm _ _
        _ = _ := W.symm.inner_map_eq_flip _ _
    exact (inner_sub_left _ _ _).trans <| by
      rw [hBoostSymm, xSymm u v, ← inner_sub_right]
  have hComm : (inner ℂ ψ (Y (Δ ψ) - Δ (Y ψ))).im =
      2 * (inner ℂ (Y ψ) (Δ ψ)).im := by
    rw [inner_sub_right, ← ySymm ψ (Δ ψ), ← hDeltaSymm ψ (Y ψ),
      ← inner_conj_symm (𝕜 := ℂ) (Y ψ) (Δ ψ), Complex.sub_im, Complex.conj_im]
    ring
  have hSignal : (|leading| - eC) / 2 ≤ |(inner ℂ y (Δ ψ)).im| := by
    let c := (inner ℂ ψ (Y (Δ ψ) - Δ (Y ψ))).im
    have hLeading : |leading| ≤ |c| + eC := by
      calc
        |leading| = |c + (leading - c)| := by congr 1; ring
        _ ≤ |c| + |leading - c| := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) ((abs_sub_comm leading c).le.trans hError)
    change |leading| ≤ |(inner ℂ ψ (Y (Δ ψ) - Δ (Y ψ))).im| + eC at hLeading
    rw [hComm, hMixed, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hLeading
    linarith only [hLeading]
  have hClockCompl (v : H) : Pᗮ.starProjection (W v) = W (Pᗮ.starProjection v) := by
    simp only [Submodule.starProjection_orthogonal, sub_apply,
      ContinuousLinearMap.id_apply, clockBoost, map_sub]
  have hReject : ‖Pᗮ.starProjection (Δ ψ)‖ ≤ 2 * bX := by
    rw [hCancel, map_sub, hClockCompl]
    calc
      _ ≤ ‖W (Pᗮ.starProjection x)‖ + ‖Pᗮ.starProjection x‖ := norm_sub_le _ _
      _ = 2 * ‖Pᗮ.starProjection x‖ := by rw [W.norm_map, two_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left xBound (by norm_num)
  have hCross (u v : H) : inner ℂ (P.starProjection u) (Pᗮ.starProjection v) = 0 :=
    (P.mem_orthogonal _).1 (Pᗮ.starProjection_apply_mem _) _ (P.starProjection_apply_mem _)
  have hMixedSplit : inner ℂ y (Δ ψ) =
      inner ℂ (P.starProjection y) (P.starProjection (Δ ψ)) +
        inner ℂ (Pᗮ.starProjection y) (Pᗮ.starProjection (Δ ψ)) := by
    calc
      _ = inner ℂ (P.starProjection y + Pᗮ.starProjection y)
          (P.starProjection (Δ ψ) + Pᗮ.starProjection (Δ ψ)) := by
        rw [P.starProjection_add_starProjection_orthogonal,
          P.starProjection_add_starProjection_orthogonal]
      _ = _ := by
        rw [inner_add_left, inner_add_right, inner_add_right, hCross,
          inner_eq_zero_symm.1 (hCross (Δ ψ) y), add_zero, zero_add]
  have hImag (u v : H) : |(inner ℂ u v).im| ≤ ‖u‖ * ‖v‖ :=
    (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
  have hInNorm : ‖P.starProjection y‖ ≤ 1 :=
    (P.norm_starProjection_apply_le y).trans
      ((Sᗮ.norm_starProjection_apply_le (Y ψ)).trans yNorm)
  have hTotal : |(inner ℂ y (Δ ψ)).im| ≤ ‖P.starProjection (Δ ψ)‖ + 2 * bX * bY := by
    have hYTail : 0 ≤ bY := (norm_nonneg _).trans yBound
    calc
      _ ≤ |(inner ℂ (P.starProjection y) (P.starProjection (Δ ψ))).im| +
          |(inner ℂ (Pᗮ.starProjection y) (Pᗮ.starProjection (Δ ψ))).im| := by
        rw [hMixedSplit, Complex.add_im]
        exact abs_add_le _ _
      _ ≤ ‖P.starProjection y‖ * ‖P.starProjection (Δ ψ)‖ +
          ‖Pᗮ.starProjection y‖ * ‖Pᗮ.starProjection (Δ ψ)‖ :=
        add_le_add (hImag _ _) (hImag _ _)
      _ ≤ 1 * ‖P.starProjection (Δ ψ)‖ + bY * (2 * bX) :=
        add_le_add (mul_le_mul_of_nonneg_right hInNorm (norm_nonneg _))
          (mul_le_mul yBound hReject (norm_nonneg _) hYTail)
      _ = _ := by ring
  rw [max_le_iff]
  exact ⟨norm_nonneg _, by linarith only [hSignal, hTotal]⟩
