-- Prove2me | solution 1 for YM67GlueballCerts.table2_all_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:04:26.656347+00:00
-- url     : https://prove2.me/submissions/8820637c-6afc-4183-b454-0d7bceeb87d7

import Definitions.hex_9b.hex_e3.Def_GlueballCerts_83Q8V4

open YM67GlueballCerts

theorem solution : table2.all checkHaarRow = true := by rfl
