-- Prove2me | solution 1 for NoLowDegTest.fact_3_21
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:21:00.545136+00:00
-- url     : https://prove2.me/submissions/20056a9e-b992-4c89-b232-4d309b367ec5

import Mathlib
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

theorem P2M_303222af_range_mul_transpose {m t : ℕ} {K : Type*} [Field K]
    (X : Matrix (Fin m) (Fin t) K) (hX : X.rank = t) :
    LinearMap.range (X * Xᵀ).mulVecLin = LinearMap.range X.mulVecLin := by
  have htop : LinearMap.range Xᵀ.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Xᵀ.rank = t := by rw [Matrix.rank_transpose]; exact hX
    rw [Module.finrank_fin_fun]
    exact h1
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp, htop, Submodule.map_top]

theorem solution {m q t : ℕ} [Fact q.Prime] (X Y : Matrix (Fin m) (Fin t) (ZMod q))
    (hX : X.rank = t) (hXY : X * Xᵀ = Y * Yᵀ) :
    Y.rank = t ∧ LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin := by
  have hRX := P2M_303222af_range_mul_transpose X hX
  have hYY : (Y * Yᵀ).rank = t := by
    rw [← hXY]
    unfold Matrix.rank
    rw [hRX]
    exact hX
  have hY : Y.rank = t := by
    have h1 := Matrix.rank_mul_le_left Y Yᵀ
    have h2 : Y.rank ≤ t := by simpa using Matrix.rank_le_width Y
    omega
  refine ⟨hY, ?_⟩
  rw [← hRX, hXY, P2M_303222af_range_mul_transpose Y hY]
