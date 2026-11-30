-- Prove2me | solution 1 for TunnellMap.Examples41.generator_exhausted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:09:34.397145+00:00
-- url     : https://prove2.me/submissions/433d5266-4f92-46f7-8e74-ce9dd84ad526

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_6f.hex_49.Thm_TunnellMap_BlockGen_advance_nil_of_gt


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution : advance s2 frame41 ⟨21, []⟩ = none :=
  advance_nil_of_gt (s := s2) frame41 (by decide)
end TunnellMap.Examples41
