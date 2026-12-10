-- Prove2me | solution 1 for MitoAtpModulationCert.hopfield_zpe_exceeds_catalytic_barrier_2p9x
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:59:07.664821+00:00
-- url     : https://prove2.me/submissions/2572bd8b-9455-4849-a583-a895672e4f24

theorem solution (w0 nu_m nu_p : Int)
    (hTRK : nu_p * nu_m = w0 * w0) :
    nu_m * (nu_p + nu_m - 2 * w0) = (w0 - nu_m) * (w0 - nu_m) /\
    (87 - 71) * (87 - 71) = 256 /\
    7455 * 71 * 1000 < 128 * 4135668 /\
    128 * 4135668 < 7457 * 71 * 1000 /\
    292 * 2547 < 7455 * 100 := by
  have hId : nu_m * (nu_p + nu_m - 2 * w0) = (w0 - nu_m) * (w0 - nu_m) := by
    have hL : nu_m * (nu_p + nu_m - 2 * w0) = nu_p * nu_m + nu_m * nu_m - 2 * (w0 * nu_m) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_comm nu_m nu_p]
      have h2 : nu_m * (2 * w0) = 2 * (w0 * nu_m) := by
        calc nu_m * (2 * w0) = (nu_m * 2) * w0 := (Int.mul_assoc nu_m 2 w0).symm
          _ = (2 * nu_m) * w0 := by rw [Int.mul_comm nu_m 2]
          _ = 2 * (nu_m * w0) := Int.mul_assoc 2 nu_m w0
          _ = 2 * (w0 * nu_m) := by rw [Int.mul_comm nu_m w0]
      rw [h2]
    have hR : (w0 - nu_m) * (w0 - nu_m) = w0 * w0 + nu_m * nu_m - 2 * (w0 * nu_m) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm nu_m w0]
      omega
    rw [hL, hR, hTRK]
  exact ⟨hId, rfl, by decide, by decide, by decide⟩
