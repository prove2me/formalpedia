-- Prove2me | solution 1 for YmBhanotCreutz.local_plaquette_count_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:45:58.079234+00:00
-- url     : https://prove2.me/submissions/b07785fa-6fb4-45fd-9316-8a60620f4f38

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_ce.hex_8b.Thm_YmBhanotCreutz_add_assoc_pure
import Theorems.hex_d7.hex_37.Thm_YmBhanotCreutz_add_comm_pure
import Theorems.hex_53.hex_95.Thm_YmBhanotCreutz_mul_add_pure
import Theorems.hex_ca.hex_16.Thm_YmBhanotCreutz_mul_assoc_pure

open YmBhanotCreutz

theorem solution (m : Nat) :
    1 + 4 * (2 * m + 1) = 8 * m + 5 := by
  rw [mul_add_pure 4 (2 * m) 1]
  have h1 : 4 * (2 * m) = 8 * m := by
    rw [← mul_assoc_pure 4 2 m]
  rw [h1, ← add_assoc_pure 1 (8 * m) 4, add_comm_pure 1 (8 * m), add_assoc_pure (8 * m) 1 4]
