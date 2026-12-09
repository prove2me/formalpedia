-- Prove2me | solution 1 for SignedBrouwerCore.cert_taylor_q3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:39:54.441015+00:00
-- url     : https://prove2.me/submissions/de57db93-d3a4-4405-8844-1ba698904dc9

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution  : taylorCheck 3   28   7   21   21 = true := rfl
