-- Prove2me | Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDirectory
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T21:12:23.603306+00:00
-- url     : https://prove2.me/theorems/ccea9d77-49f8-5d21-a03f-00b2c04910bb
-- title:
--   Piece directory and packed position addresses for the expander scheduler
-- statement:
--   The coordinator stores its directory in context zero. The layout gives distinct addresses to decomposition keys and packed output positions.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def pieceDirectoryAddress (s : ArithmeticState) (key : ℕ) : ℕ :=
  contextAddress (s.nr 2) 0 (s.nr 56+2*key)

def pieceContextAddress (s : ArithmeticState) (key : ℕ) := pieceDirectoryAddress s (2*key)

def packedPositionAddress (s : ArithmeticState) (id : ℕ) := pieceDirectoryAddress s (2*id+1)

private def directoryPrelude : List ArithmeticInstruction :=
  [.natAdd 0 27 27,.natAdd 0 56 0]

private def directoryTail (store : Bool) : List ArithmeticInstruction :=
  [.natSub 4 4 1,if store then .natStore 4 26 else .natLoad 26 4]

def pieceDirectoryCode (store : Bool) : List ArithmeticInstruction :=
  directoryPrelude ++ contextAddressCode.map (relocateBranch directoryPrelude.length) ++
    directoryTail store

end AdaptiveRefresh.Main.Reduction


