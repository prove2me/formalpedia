-- Prove2me | solution 1 for ssc_d1_entry_query_parser
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:09.331306+00:00
-- url     : https://prove2.me/submissions/2093f818-3e77-4d37-95e7-f341d4175b8a

import Definitions.hex_da.hex_f8.Def_SscNetworkReader
import Theorems.hex_c5.hex_77.Thm_ssc_d1_input_parser
open Ssc Ssc.D1 Ssc.PortReadFacts

theorem solution (I : Ssc.D1.Input) (v : Ssc.D1.Vertex I) (args : List Bool) (tail : List Ssc.Symbol)
    (length : args.length=(Ssc.D1.ports I v).length) :
    Ssc.D1.Reader.call (Ssc.D1.query I v args++tail)=some (⟨I.prec,Sum.elim I.leftDescription I.rightDescription v,args⟩,tail) := by
  cases v with
  | inl i =>
    simp [Reader.call,query,List.append_assoc,ssc_d1_input_parser,Reader.vertexTag,Reader.bit,indexRead,←length,readBits]
  | inr i =>
    simp [Reader.call,query,List.append_assoc,ssc_d1_input_parser,Reader.vertexTag,Reader.bit,indexRead,←length,readBits]
