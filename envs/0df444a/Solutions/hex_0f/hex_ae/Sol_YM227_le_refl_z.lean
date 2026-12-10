-- Prove2me | solution 1 for YM227.le_refl_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:21:53.197082+00:00
-- url     : https://prove2.me/submissions/66bfe540-3193-4f7e-b551-cdaca62684ce

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution (a : Nat) : a <= a := Nat.le_refl a
