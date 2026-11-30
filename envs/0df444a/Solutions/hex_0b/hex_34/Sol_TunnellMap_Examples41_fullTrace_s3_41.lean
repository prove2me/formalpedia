-- Prove2me | solution 1 for TunnellMap.Examples41.fullTrace_s3_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:42:26.880473+00:00
-- url     : https://prove2.me/submissions/b9f36bf4-2c8b-451a-80b1-46992199bbb0

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Theorems.hex_44.hex_27.Thm_TunnellMap_BlockGen_blocksFromK_eq
import Theorems.hex_b0.hex_d2.Thm_TunnellMap_RecordDA_frameExecK_eq
import Theorems.hex_25.hex_63.Thm_TunnellMap_RecordDA_framesExec_apply
attribute [local simp] TunnellMap.RecordDA.framesExec_apply



set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    fullTrace s3 (framesExec squarefree41 s3) =
      [⟨key41 5 1 (-1) (-1), ⟨0, -3, 4⟩, 1⟩,
       ⟨key41 5 1 1 (-1), ⟨-4, 3, 0⟩, -1⟩,
       ⟨key41 20 1 (-4) (-1), ⟨0, -3, -4⟩, -1⟩,
       ⟨key41 20 1 4 (-1), ⟨-4, -3, 0⟩, -1⟩] := by
  rw [fullTrace, framesExec_apply, ← frameExecK_eq squarefree41,
    ← blocksFromK_eq (n := 41) (s := s3) (by norm_num) _ 21 1 (by norm_num)
      (by decide)]
  decide +kernel
end TunnellMap.Examples41
