-- Prove2me | solution 1 for Airr_8HWV0M.ym91_table2_dispersion_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:23:33.648563+00:00
-- url     : https://prove2.me/submissions/96d52177-570e-4764-8daa-9083eb4bb497

import Definitions.hex_fb.hex_f4.Def_MesonDispersionCerts_8HWV0M

open Airr_8HWV0M

theorem solution : allCheck checkDisp table2 = true := rfl
