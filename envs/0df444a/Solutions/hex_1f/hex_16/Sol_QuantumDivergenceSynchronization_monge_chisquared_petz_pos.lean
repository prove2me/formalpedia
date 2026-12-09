-- Prove2me | solution 1 for QuantumDivergenceSynchronization.monge_chisquared_petz_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:42:02.542844+00:00
-- url     : https://prove2.me/submissions/879036d6-b915-45ff-bfea-8a16d3391d69

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (ai aj br bs : Int)
    (hai : aj < ai) (haj : 0 < aj) (hbr : bs < br) :
    (-(ai - br) * (ai - br) * bs + (ai - bs) * (ai - bs) * br
      + (aj - br) * (aj - br) * bs - (aj - bs) * (aj - bs) * br)
      = (ai - aj) * (ai + aj) * (br - bs) ∧
    0 < (ai - aj) * (ai + aj) * (br - bs) := by
  have hid : -(ai - br) * (ai - br) * bs + (ai - bs) * (ai - bs) * br
      + (aj - br) * (aj - br) * bs - (aj - bs) * (aj - bs) * br
      = (ai - aj) * (ai + aj) * (br - bs) := by
    simp only [Int.neg_mul, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have c1 : br * ai = ai * br := Int.mul_comm br ai
    have c2 : bs * ai = ai * bs := Int.mul_comm bs ai
    have c3 : br * aj = aj * br := Int.mul_comm br aj
    have c4 : bs * aj = aj * bs := Int.mul_comm bs aj
    have c5 : aj * ai = ai * aj := Int.mul_comm aj ai
    have c6 : br * br * bs = br * (br * bs) := Int.mul_assoc br br bs
    have c7 : bs * bs * br = bs * (br * bs) := by
      rw [Int.mul_assoc bs bs br, Int.mul_comm bs br]
    have c8 : ai * br * bs = ai * (br * bs) := Int.mul_assoc ai br bs
    have c9 : ai * bs * br = ai * (br * bs) := by
      rw [Int.mul_assoc ai bs br, Int.mul_comm bs br]
    have c10 : aj * br * bs = aj * (br * bs) := Int.mul_assoc aj br bs
    have c11 : aj * bs * br = aj * (br * bs) := by
      rw [Int.mul_assoc aj bs br, Int.mul_comm bs br]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
    omega
  have hp1 : 0 < (ai - aj) * (ai + aj) := mul_pos_of_pos _ _ (by omega) (by omega)
  have hp2 : 0 < (ai - aj) * (ai + aj) * (br - bs) := mul_pos_of_pos _ _ hp1 (by omega)
  exact ⟨hid, hp2⟩
