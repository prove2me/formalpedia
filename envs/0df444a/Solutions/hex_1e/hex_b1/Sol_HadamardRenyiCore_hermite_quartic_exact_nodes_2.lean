-- Prove2me | solution 2 for HadamardRenyiCore.hermite_quartic_exact_nodes
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:01:50.851971+00:00
-- url     : https://prove2.me/submissions/622a1b7e-ac27-4ded-a24e-229d086456d4

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_51.hex_91.Thm_HadamardRenyiCore_hermite_quartic_identity

open HadamardRenyiCore

theorem solution (M b : Int) :
    hermiteQuad M b b = (b * b) * (b * b) ∧ hermiteQuad M b M = (M * M) * (M * M) := by
  constructor
  · have h := hermite_quartic_identity M b b
    have hz : ((b - b) * (b - b)) * ((M - b) * (M + b + 2 * b)) = 0 := by simp
    omega
  · have h := hermite_quartic_identity M b M
    have hz : ((M - b) * (M - b)) * ((M - M) * (M + M + 2 * b)) = 0 := by simp
    omega
