-- Prove2me | solution 1 for QuantumCRNT.T13_L2_le_chatelier_shift_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:37:05.447913+00:00
-- url     : https://prove2.me/submissions/49ff1afa-b52e-44c2-8aa8-fe0bb52a560c

import Theorems.hex_a3.hex_e2.Thm_QuantumCRNT_mul_pos_int

open QuantumCRNT

theorem solution (k12 k21 Om g : Int)
    (h12 : 0 < k12) (h21 : 0 < k21) (hOm : 0 < Om) (hg : 0 ≤ g) :
    (k12 + k21) * (2 * g + k12 + k21) <
    8 * (Om * Om) + (k12 + k21) * (2 * g + k12 + k21) := by
  have hsq : 0 < Om * Om := mul_pos_int hOm hOm
  have _ := h12; have _ := h21; have _ := hg
  omega
