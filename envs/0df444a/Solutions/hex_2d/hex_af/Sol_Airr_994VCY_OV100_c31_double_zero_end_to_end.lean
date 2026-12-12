-- Prove2me | solution 1 for Airr_994VCY.OV100.c31_double_zero_end_to_end
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:27:41.702511+00:00
-- url     : https://prove2.me/submissions/f5be848e-e8f8-4f75-b0f7-52ec2798406f

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_d1.hex_09.Thm_Airr_994VCY_OV100_c31_bloch_polynomial_exact
import Theorems.hex_30.hex_6b.Thm_Airr_994VCY_OV100_c31_double_zero_rigidity
import Theorems.hex_89.hex_1d.Thm_Airr_994VCY_OV100_c31_double_zero_sos_identity

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D12 D14 trQ2 sQs Q14 Ccross : Int)
    (hD14 : D14 = D12 * D12)
    (hD0 : 0 ≤ D12) (hD16 : D12 ≤ 16) (hQ : 0 ≤ Q14) (hC : 0 ≤ Ccross)
    (hQ14 : 24 * Q14 = 24 * trQ2 - 12 * sQs + D14)
    (hCr : 3 * Ccross = 8 * D12 - 3 * sQs) :
    let diff48 :=
      12 * ((16 - D12) * (8 + D12)) -
      4 * (264 - 12 * D12 - (8 - 16 * D12 + 3 * D14 + 6 * trQ2 - 12 * sQs)) -
      2 * ((16 - D12) * (16 - D12))
    0 ≤ diff48 ∧
    (diff48 = 0 ↔ (D12 = 0 ∧ Q14 = 0 ∧ Ccross = 0) ∨ (D12 = 16 ∧ Q14 = 0 ∧ Ccross = 0)) := by
  dsimp only
  have hpoly := c31_bloch_polynomial_exact D12 D14 trQ2 sQs hD14
  have hsos := c31_double_zero_sos_identity D12 D14 trQ2 sQs Q14 Ccross hQ14 hCr
  have h16 : 16 * D12 - D14 = D12 * (16 - D12) := by
    rw [hD14, Int.mul_sub, Int.mul_comm D12 16]
  rw [hpoly, hsos, h16]
  exact c31_double_zero_rigidity D12 Q14 Ccross hD0 hD16 hQ hC
