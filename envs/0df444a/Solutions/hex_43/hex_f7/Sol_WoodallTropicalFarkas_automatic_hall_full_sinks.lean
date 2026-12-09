-- Prove2me | solution 1 for WoodallTropicalFarkas.automatic_hall_full_sinks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:49:56.782877+00:00
-- url     : https://prove2.me/submissions/57a85a92-4969-4275-93a8-cd4c8fdbedfd

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (nVplus rho nVminus : Int)
    (hbal : nVminus = nVplus + rho) :
    nVplus + rho - nVminus = 0 := by
  omega
