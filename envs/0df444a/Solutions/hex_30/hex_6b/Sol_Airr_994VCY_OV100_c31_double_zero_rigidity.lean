-- Prove2me | solution 1 for Airr_994VCY.OV100.c31_double_zero_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:27:30.30452+00:00
-- url     : https://prove2.me/submissions/619b0804-7ea2-46cb-97ba-fd9beb07dcbd

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D12 Q14 Ccross : Int)
    (hD0 : 0 ≤ D12) (hD16 : D12 ≤ 16) (hQ : 0 ≤ Q14) (hC : 0 ≤ Ccross) :
    0 ≤ 24 * Q14 + 36 * Ccross + 3 * (D12 * (16 - D12)) ∧
    (24 * Q14 + 36 * Ccross + 3 * (D12 * (16 - D12)) = 0 ↔
      (D12 = 0 ∧ Q14 = 0 ∧ Ccross = 0) ∨ (D12 = 16 ∧ Q14 = 0 ∧ Ccross = 0)) := by
  have hprod : 0 ≤ D12 * (16 - D12) := Int.mul_nonneg hD0 (by omega)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hQ0 : Q14 = 0 := by omega
    have hC0 : Ccross = 0 := by omega
    have hP0 : D12 * (16 - D12) = 0 := by omega
    rcases Int.lt_or_eq_of_le hD0 with hDpos | hDz
    · rcases Int.lt_or_eq_of_le hD16 with hDlt | hDtop
      · have : 0 < D12 * (16 - D12) := Int.mul_pos hDpos (by omega)
        omega
      · exact Or.inr ⟨hDtop, hQ0, hC0⟩
    · exact Or.inl ⟨hDz.symm, hQ0, hC0⟩
  · intro hdisj
    rcases hdisj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst h1 h2 h3 <;> decide
