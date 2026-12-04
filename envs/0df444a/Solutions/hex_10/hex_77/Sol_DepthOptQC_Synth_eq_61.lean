-- Prove2me | solution 1 for DepthOptQC.Synth.eq_61
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:15:38.739571+00:00
-- url     : https://prove2.me/submissions/43ddfbbc-9329-4018-be95-d1e3feba3fde

import Definitions.hex_e7.hex_68.Def_DepthOptQC_Synth_amp

open DepthOptQC.Synth

theorem solution {A Sy : Type*} [Fintype A] [DecidableEq A] [Fintype Sy] [DecidableEq Sy] (a₀ : A)
    (W : Matrix (A × Sy) (A × Sy) ℂ) (hW : W ∈ Matrix.unitaryGroup (A × Sy) ℂ) :
    block a₀ (amp a₀ W) = (-3 : ℂ) • block a₀ W +
      (4 : ℂ) • (block a₀ W * (block a₀ W).conjTranspose * block a₀ W) := by
  have hV : (V0 (Sy := Sy) a₀).conjTranspose * V0 (Sy := Sy) a₀ = 1 := by
    ext s t
    simp only [V0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases h : s = t
    · subst h; simp [ite_and]
    · simp [ite_and, h, Ne.symm h]
  have h1 : W * W.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have h2 : W.conjTranspose * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  unfold block amp reflR proj
  generalize V0 (Sy := Sy) a₀ = V at hV ⊢
  have hV' : ∀ X : Matrix Sy Sy ℂ, V.conjTranspose * (V * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc, hV, hV', h1, h2, smul_sub, smul_smul]
  module
