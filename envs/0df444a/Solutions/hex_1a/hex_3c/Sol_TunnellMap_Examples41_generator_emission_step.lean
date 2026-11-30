-- Prove2me | solution 1 for TunnellMap.Examples41.generator_emission_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:08:47.109794+00:00
-- url     : https://prove2.me/submissions/77507ecf-79d2-4f47-aa54-023567656dde

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_54.hex_89.Thm_TunnellMap_BlockGen_advance_cons


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution :
    advance s2 frame41 ⟨6, [genRecord2]⟩ = some (genRecord2, ⟨6, []⟩) :=
  advance_cons (s := s2) frame41 6 genRecord2 []
end TunnellMap.Examples41
