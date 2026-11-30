-- Prove2me | solution 1 for ConstGapCircuits.CG.projector_le_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:49.434329+00:00
-- url     : https://prove2.me/submissions/b4554fcb-62cb-491e-917c-87aa88f4ea67

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder
open ConstGapCircuits

theorem solution {d : ℕ} (E F : Matrix (Fin d) (Fin d) ℂ)
    (hE : E * E = E ∧ E.IsHermitian) (hF : F * F = F ∧ F.IsHermitian)
    (hfix : ∀ v : Fin d → ℂ, Matrix.mulVec F v = v → Matrix.mulVec E v = v) :
    E * F = F ∧ F * E = F ∧ (E - F).PosSemidef := by
  obtain ⟨hE1, hE2⟩ := hE
  obtain ⟨hF1, hF2⟩ := hF
  have hEF : E * F = F := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    apply hfix
    rw [Matrix.mulVec_mulVec, hF1]
  have hFE : F * E = F := by
    have h := congrArg Matrix.conjTranspose hEF
    rw [Matrix.conjTranspose_mul, hE2.eq, hF2.eq] at h
    exact h
  refine ⟨hEF, hFE, ?_⟩
  have hH : (E - F).IsHermitian := hE2.sub hF2
  have hsq : Matrix.conjTranspose (E - F) * (E - F) = E - F := by
    rw [hH.eq, sub_mul, mul_sub, mul_sub, hE1, hEF, hFE, hF1]; abel
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _
