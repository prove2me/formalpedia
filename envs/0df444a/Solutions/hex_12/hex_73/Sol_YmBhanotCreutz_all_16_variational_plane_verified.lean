-- Prove2me | solution 1 for YmBhanotCreutz.all_16_variational_plane_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:46:37.742877+00:00
-- url     : https://prove2.me/submissions/f2e5a673-9a87-435e-a7fe-a474ea2df1fd

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution :
    allVariational.all checkVariational = true := by
  decide
