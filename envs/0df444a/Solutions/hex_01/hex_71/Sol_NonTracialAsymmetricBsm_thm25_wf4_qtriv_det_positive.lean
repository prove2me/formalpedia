-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm25_wf4_qtriv_det_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:24:38.108107+00:00
-- url     : https://prove2.me/submissions/83d983d3-ddc9-4a25-8fc4-7a59cd3c673b

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (al be : Int) (hbe : 0 < be) (hal : be ≤ al) :
    0 < wf4TrivDetNum al be ∧
    let M11 : Mat2 := { a11 := 3458, a12sq := 6 * 1054 * 1054, a22 := 3660 }
    0 < M11.tr ∧ M11.det = 192 * wf4TrivDetNum 1 1 ∧ 0 < M11.det := by
  have hd : 0 ≤ al - be := by omega
  have halpos : 0 < al := by omega
  have ha2 : 0 < al * al := int_mul_pos halpos halpos
  have hb2 : 0 < be * be := int_mul_pos hbe hbe
  have hab : 0 < al * be := int_mul_pos halpos hbe
  have ha2b : 0 < (al * al) * be := int_mul_pos ha2 hbe
  have hab2 : 0 < al * (be * be) := int_mul_pos halpos hb2
  have ha2b2 : 0 < (al * al) * (be * be) := int_mul_pos ha2 hb2
  have ha3b : 0 < ((al * al) * al) * be := int_mul_pos (int_mul_pos ha2 halpos) hbe
  have ha3b2 : 0 < ((al * al) * al) * (be * be) := int_mul_pos (int_mul_pos ha2 halpos) hb2
  have ha3b3 : 0 < ((al * al) * al) * ((be * be) * be) := int_mul_pos (int_mul_pos ha2 halpos) (int_mul_pos hb2 hbe)
  have ha4b2 : 0 < ((al * al) * (al * al)) * (be * be) := int_mul_pos (int_mul_pos ha2 ha2) hb2
  have hp1 : 0 < ((al * al) * al) * ((be * be) * be) * (2592 * (al - be) + 36 * be) :=
    int_mul_pos ha3b3 (by omega)
  have hp2 : 0 < (al * al) * (be * be) * (7560 * (al - be) + 4173 * be) :=
    int_mul_pos ha2b2 (by omega)
  have hrew : wf4TrivDetNum al be =
      ((al * al) * al) * ((be * be) * be) * (2592 * (al - be) + 36 * be)
      + 2592 * (((al * al) * (al * al)) * (be * be))
      + 4356 * (((al * al) * al) * ((be * be) * be))
      + (al * al) * (be * be) * (7560 * (al - be) + 4173 * be)
      + 3456 * (((al * al) * al) * be)
      + 8100 * ((al * al) * (be * be))
      + 3462 * ((al * al) * be) + 864 * (al * al)
      + 683 * (al * (be * be)) + 2592 * (al * be) + 222 * al + 666 * be := by
    unfold wf4TrivDetNum; grind
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold Mat2.tr; decide
  · unfold Mat2.det wf4TrivDetNum; decide
  · unfold Mat2.det; decide
