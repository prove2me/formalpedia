-- Prove2me | Definitions.hex_6d.hex_9d.Def_SscNativeTask
-- name    : SscNativeTask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:31.656074+00:00
-- url     : https://prove2.me/theorems/6d9d3a66-accb-56d9-9478-b656f401dac6
-- title:
--   Calling a four-symbol Turing machine
-- statement:
--   Adapt a native single-tape machine to the word-program interface and restore its caller.

import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord

namespace Ssc.NativeTask

open TapeTask

def ports : NativeStack.Ports 3 := ⟨2,1,by decide⟩
def program {q : ℕ} (M : Machine q) : Program := ⟨3,by decide,StackCode.Workflow.native ports M⟩

end Ssc.NativeTask


