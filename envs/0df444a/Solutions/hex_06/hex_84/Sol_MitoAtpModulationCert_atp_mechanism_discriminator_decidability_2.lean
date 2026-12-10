-- Prove2me | solution 2 for MitoAtpModulationCert.atp_mechanism_discriminator_decidability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:02:13.744796+00:00
-- url     : https://prove2.me/submissions/1e7e5c80-f63a-4372-b473-f563e47b8985

theorem solution :
    100 * 2591 > 176 * 1468 /\
    292 * 2547 < 7455 * 100 /\
    73400 * 100 < 7344000 /\
    1000 * 2 = 2000 := by
  exact ⟨by decide, by decide, by decide, rfl⟩
