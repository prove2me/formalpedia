-- Prove2me | solution 2 for QuantumAllostery.T24_notch_threshold_unit_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:19:01.36781+00:00
-- url     : https://prove2.me/submissions/b8588e38-fa6f-4004-a6de-290365692c6e

theorem solution (al : Int) (hal : 0 < al) :
    0 < 1 * 1 * al + 1 - al ∧ 0 * 0 * al + 0 - al < 0 :=
  ⟨by omega, by omega⟩
