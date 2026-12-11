-- Prove2me | solution 1 for QuantumIonChannels.T33_bendixson_dulac_quenched_witness_A1_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:22:50.268007+00:00
-- url     : https://prove2.me/submissions/ae971ba6-3511-46d9-b00a-70b0450d6628

theorem solution :
    27 * (2 * 2) * (3 * 3 + 3 * 2 + 10 * 10) * (20 * 20)
    < 256 * 3 * ((3 + 2) * (3 + 2) * (3 + 2)) * (9 * 9) := by
  decide
