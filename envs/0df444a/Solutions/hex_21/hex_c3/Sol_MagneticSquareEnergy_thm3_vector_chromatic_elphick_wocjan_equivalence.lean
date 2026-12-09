-- Prove2me | solution 1 for MagneticSquareEnergy.thm3_vector_chromatic_elphick_wocjan_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:35:20.33474+00:00
-- url     : https://prove2.me/submissions/6a7722f6-cc63-4152-8d01-11f06e132093

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution (sp sm p q : Int) :
    (p * sp ≤ (sp + sm) * (p - q)) ↔ (q * (sp + sm) ≤ p * sm) := by
  have hid : (sp + sm) * (p - q) - p * sp = p * sm - q * (sp + sm) := by
    simp only [Int.mul_sub, Int.add_mul, Int.mul_add]
    have h1 : sp * p = p * sp := Int.mul_comm sp p
    have h2 : sm * p = p * sm := Int.mul_comm sm p
    have h3 : sp * q = q * sp := Int.mul_comm sp q
    have h4 : sm * q = q * sm := Int.mul_comm sm q
    omega
  constructor <;> intro h <;> omega
