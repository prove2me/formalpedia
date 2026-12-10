-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.plob_3db_antidegradable_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:12:49.729118+00:00
-- url     : https://prove2.me/submissions/27a8f44e-a69b-4668-bedd-939030548617

theorem solution (e D : Int) (hD : 0 < D) :
    (2 * e <= D -> e <= D - e) /\
    (D < 2 * e -> D - e < e) := by
  have _ := hD
  exact ⟨fun h => by omega, fun h => by omega⟩
