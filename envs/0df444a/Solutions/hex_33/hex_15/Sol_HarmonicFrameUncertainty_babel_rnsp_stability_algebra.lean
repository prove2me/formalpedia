-- Prove2me | solution 1 for HarmonicFrameUncertainty.babel_rnsp_stability_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:46:51.478263+00:00
-- url     : https://prove2.me/submissions/a40225c4-b4e0-4abe-a65c-f4331b28b989

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (D g hS hSc tail tauEta : Int)
    (hg : 0 ≤ g) (hlt : g < D)
    (hrnsp : D * hS ≤ g * hSc + 2 * D * tauEta)
    (hcone : hSc ≤ hS + 2 * tail) :
    (D - g) * (hS + hSc) ≤ 2 * (D + g) * tail + 4 * D * tauEta := by
  have h1 : g * hSc ≤ g * (hS + 2 * tail) := Int.mul_le_mul_of_nonneg_left hcone hg
  rw [Int.mul_add] at h1
  have h2 : (D - g) * hS ≤ 2 * (g * tail) + 2 * (D * tauEta) := by
    rw [Int.sub_mul]
    have t1 : g * (2 * tail) = 2 * (g * tail) := by
      rw [← Int.mul_assoc, Int.mul_comm g 2, Int.mul_assoc]
    have t2 : 2 * D * tauEta = 2 * (D * tauEta) := Int.mul_assoc _ _ _
    omega
  have h3 : (D - g) * (hS + hSc) ≤ (D - g) * (2 * hS + 2 * tail) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h4 : (D - g) * (2 * hS + 2 * tail) = 2 * ((D - g) * hS) + 2 * ((D - g) * tail) := by
    rw [Int.mul_add, ← Int.mul_assoc (D - g) 2 hS, Int.mul_comm (D - g) 2, Int.mul_assoc 2 (D - g) hS,
        ← Int.mul_assoc (D - g) 2 tail, Int.mul_comm (D - g) 2, Int.mul_assoc 2 (D - g) tail]
  have h5 : 2 * ((D - g) * tail) + 4 * (g * tail) = 2 * (D + g) * tail := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul]
    have s1 : 2 * (D * tail) = 2 * D * tail := (Int.mul_assoc 2 D tail).symm
    have s2 : 2 * (g * tail) = 2 * g * tail := (Int.mul_assoc 2 g tail).symm
    omega
  have h6 : 4 * D * tauEta = 4 * (D * tauEta) := Int.mul_assoc 4 D tauEta
  omega
