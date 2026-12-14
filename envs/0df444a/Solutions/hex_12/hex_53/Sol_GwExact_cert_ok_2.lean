-- Prove2me | solution 2 for GwExact.cert_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:15:51.399136+00:00
-- url     : https://prove2.me/submissions/3fd1feb5-6116-4999-99c2-068c6886c953

module
public import Definitions.hex_59.hex_fc.Def_GwExact_Rank
public import Definitions.hex_37.hex_6d.Def_GwExact_Cert
public import Definitions.hex_8c.hex_5d.Def_GwExact_Upper
set_option autoImplicit true
@[expose] public section
public section
open GwExact
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : checkGw 53 5 4 cert = true := by
  first | rfl | decide
