-- Prove2me | solution 1 for QuantumKineticProofreading.T12_N1_dephasing_strict_decrease_super_rabi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:38:42.995327+00:00
-- url     : https://prove2.me/submissions/633f3785-c359-456c-bd9e-895d5f7cc852

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_2d.hex_14.Thm_QuantumKineticProofreading_T10_N1_dephasing_monotonicity_identity
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q Om g gphi1 gphi2 : Int)
    (hp : 0 < p) (hq : p < q) (hg : 0 < g) (hgp : gphi1 < gphi2)
    (hrabi : q * (g * g) < 4 * (Om * Om) * p) :
    n1DrivenNum p Om g gphi2 * n1DrivenDen p q Om g gphi1 <
    n1DrivenNum p Om g gphi1 * n1DrivenDen p q Om g gphi2 := by
  have hid := T10_N1_dephasing_monotonicity_identity p q Om g gphi1 gphi2
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hdg : 0 < gphi2 - gphi1 := by omega
  have hgap : 0 < 4 * (Om * Om) * p - q * (g * g) := by omega
  have h1 : 0 < p * p * p := int_mul_pos (int_mul_pos hp hp) hp
  have h2 : 0 < p * p * p * q := int_mul_pos h1 hqpos
  have h3 : 0 < p * p * p * q * g := int_mul_pos h2 hg
  have h4 : 0 < p * p * p * q * g * (q - p) := int_mul_pos h3 hqp
  have h5 : 0 < p * p * p * q * g * (q - p) * (gphi2 - gphi1) := int_mul_pos h4 hdg
  have h6 : 0 < p * p * p * q * g * (q - p) * (gphi2 - gphi1) * (4 * (Om * Om) * p - q * (g * g)) :=
    int_mul_pos h5 hgap
  have hsign : (p * p * p) * q * g * (q - p) * (gphi2 - gphi1) * (q * (g * g) - 4 * (Om * Om) * p) =
      -((p * p * p) * q * g * (q - p) * (gphi2 - gphi1) * (4 * (Om * Om) * p - q * (g * g))) := by
    have hsub : q * (g * g) - 4 * (Om * Om) * p = -(4 * (Om * Om) * p - q * (g * g)) := by omega
    rw [hsub, Int.mul_neg]
  omega
