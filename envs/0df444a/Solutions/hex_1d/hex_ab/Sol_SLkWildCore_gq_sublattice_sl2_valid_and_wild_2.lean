-- Prove2me | solution 2 for SLkWildCore.gq_sublattice_sl2_valid_and_wild
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:22:23.291382+00:00
-- url     : https://prove2.me/submissions/a35e2f29-3e52-4a01-b839-e7278c09a017

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkGq = true := by decide
