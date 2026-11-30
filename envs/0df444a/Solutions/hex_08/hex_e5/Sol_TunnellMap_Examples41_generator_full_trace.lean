-- Prove2me | solution 1 for TunnellMap.Examples41.generator_full_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:57:18.732968+00:00
-- url     : https://prove2.me/submissions/10cdeaeb-2bd7-46ca-b0f3-6c369b0df250

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_44.hex_27.Thm_TunnellMap_BlockGen_blocksFromK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution :
    fullTrace s2 frame41 = [genRecord1, genRecord2, genRecord3, genRecord4] := by
  rw [fullTrace, ← blocksFromK_eq (n := 41) (s := s2) (by norm_num) frame41 21 1
    (by norm_num) (by decide)]
  decide +kernel
end TunnellMap.Examples41
