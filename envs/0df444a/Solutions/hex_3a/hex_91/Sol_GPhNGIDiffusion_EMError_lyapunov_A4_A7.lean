-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lyapunov_A4_A7
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:43.743751+00:00
-- url     : https://prove2.me/submissions/b21a6dae-561f-41fc-8398-4e8555cca931

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov

open Matrix
open GPhNGIDiffusion.EMError

/-- The one-phase model: `α = 1`, `β = 0`, `p = v = 1`, `P = 0`, `σ = 1`, so `R = 1`. -/
noncomputable def oneModel : Model 1 where
  α := 1
  β := 0
  p := fun _ => 1
  v := fun _ => 1
  P := 0
  σ := 1
  hα := one_pos
  hp_nonneg := fun _ => zero_le_one
  hp_sum := by simp
  hv := fun _ => one_pos
  hP_nonneg := fun _ _ => le_refl 0
  hP_rowsum := fun _ => by simp
  hP_diag := fun _ => rfl
  hP_inv := by simp
  hζ := by
    have : (diagonal (fun _ : Fin 1 => (1 : ℝ))) = 1 := diagonal_one
    simp [this]
  hell := ⟨1, one_pos, fun ξ => by simp⟩

lemma oneModel_R : oneModel.R = 1 := by
  simp [Model.R, oneModel]

theorem solution : ¬ (∀ {d : ℕ} (M : Model d),
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 c₁ c₁' : ℝ),
      Q.PosDef ∧ (∑ i, ∑ j, |Q i j|) = 1 ∧
      (-(Q * M.R + M.Rᵀ * Q)).PosDef ∧
      (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef ∧
      0 < κ ∧ 0 < c2 ∧
      IsLyapunovFn M (lyapunovA4 M Q κ c2) c₁ c₁') := by
  intro h
  obtain ⟨Q, κ, c2, c₁, c₁', hQ, -, hneg, -⟩ := h oneModel
  rw [oneModel_R] at hneg
  have hx : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro h0; have := congrFun h0 0; simp at this
  have h1 := hQ.dotProduct_mulVec_pos hx
  have h2 := hneg.dotProduct_mulVec_pos hx
  simp only [Matrix.mul_one, transpose_one, Matrix.one_mul, neg_mulVec, dotProduct_neg,
    add_mulVec, dotProduct_add] at h2
  linarith
