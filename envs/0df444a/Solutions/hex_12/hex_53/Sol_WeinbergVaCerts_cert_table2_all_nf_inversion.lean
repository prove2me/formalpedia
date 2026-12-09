-- Prove2me | solution 1 for WeinbergVaCerts.cert_table2_all_nf_inversion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:26:38.046409+00:00
-- url     : https://prove2.me/submissions/d022ba7f-f2a0-4bcc-b580-4746362385cf

import Definitions.hex_39.hex_32.Def_WeinbergVaCerts_8TZTH5

open WeinbergVaCerts

theorem solution :
    checkT2Mono table2 = true := by rfl
