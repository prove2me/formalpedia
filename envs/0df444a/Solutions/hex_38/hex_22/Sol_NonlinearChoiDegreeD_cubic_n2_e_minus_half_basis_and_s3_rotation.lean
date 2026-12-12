-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_n2_e_minus_half_basis_and_s3_rotation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:19:21.990377+00:00
-- url     : https://prove2.me/submissions/413d5c74-16a5-4d0f-9b7c-b1e23d0bf50f

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    (∀ i : Fin 16, mat16Vec cubicC3N2 eHalfV1 i = -3 * eHalfV1 i) ∧
    (∀ i : Fin 16, mat16Vec cubicC3N2 eHalfV2 i = -3 * eHalfV2 i) ∧
    vec16Dot eHalfV1 eHalfV1 = 4 ∧
    vec16Dot eHalfV2 eHalfV2 = 12 ∧
    vec16Dot eHalfV1 eHalfV2 = 0 ∧
    (∀ i : Fin 16, 2 * applyCyc16 eHalfV1 i = -eHalfV1 i - eHalfV2 i) ∧
    (∀ i : Fin 16, 2 * applyCyc16 eHalfV2 i = 3 * eHalfV1 i - eHalfV2 i) := by
  decide
