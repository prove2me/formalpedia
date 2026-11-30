-- Prove2me | solution 1 for O3.traceExact_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:14.162294+00:00
-- url     : https://prove2.me/submissions/4a153da2-c616-4418-9955-c346489d4a98

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {oracle : PairOracle d} {s t : OracleTrace d}
    (hs : TraceExact oracle s) (ht : TraceExact oracle t) :
    TraceExact oracle (s ++ t) := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact hs o ho
  · exact ht o ho
end O3
