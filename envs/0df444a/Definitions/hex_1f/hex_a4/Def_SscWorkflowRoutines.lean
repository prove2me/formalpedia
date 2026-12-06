-- Prove2me | Definitions.hex_1f.hex_a4.Def_SscWorkflowRoutines
-- name    : SscWorkflowRoutines
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:17.154062+00:00
-- url     : https://prove2.me/theorems/1fa483c4-1091-5870-9cbe-9f38a610a6d6
-- title:
--   Common register interface for compiled and native routines
-- statement:
--   Compiled word procedures and simulations of a supplied Turing machine enter and exit at the same register boundaries.

import Definitions.hex_df.hex_f8.Def_SscStackWorkflow
import Definitions.hex_cb.hex_c6.Def_SscNativeRun
import Definitions.hex_26.hex_6d.Def_SscNativeCall

namespace Ssc.StackCode.Workflow

open WordCode OAI.Algorithms.SubexponentialSAT

def word {v} (p : Proc v) : Routine (v+3) where
  State := BitControl.Control 2 (StructuredCalls.size p.code+1)
  code := BitControl.table (StructuredCalls.compiled p.code 0 0)
  entry := (some (StructuredCalls.compiled p.code (0:Fin (v+3)) 0).entry,fun _=>false)

theorem wordReturns {v B} (p : Proc v) (s : Store v)
    (room : (pack (ListRegisterProgram.wordStore s)).length+p.bound s+1≤B) :
    ∃ t≤p.bound s+1, (word p).Returns B (ListRegisterProgram.wordStore s) t
      (ListRegisterProgram.wordStore (p.result s)) := by
  obtain ⟨n,hn,r,ok⟩ := p.run s (fun _=>false)
  have path := StructuredCalls.compiled_halt_trace ok (0:Fin (v+3)) 0
  refine ⟨n+1,by omega,(none,r),rfl,?_⟩
  apply BitControl.tracePolynomial _ path
  change (pack (ListRegisterProgram.wordStore s)).length+(n+1)≤B
  omega

def logicalPorts {v} (p : NativeStack.Ports v) : NativeStack.Ports (v+3) :=
  ⟨ListRegisterProgram.port p.left,ListRegisterProgram.port p.right,fun h=>p.separate (ListRegisterProgram.port_inj.mp h)⟩

def native {v q} (p : NativeStack.Ports v) (M : Machine q) : Routine (v+3) where
  State := NativeStack.CallState q
  code := NativeStack.call (logicalPorts p) M
  entry := .enter

theorem frameWord {v} (p : NativeStack.Ports v) (s : Store v) (l r : List Bool) :
    NativeStack.frame (logicalPorts p) (ListRegisterProgram.wordStore s) l r =
      ListRegisterProgram.wordStore (Function.update (Function.update s p.left l) p.right r) := by
  rw [ListRegisterProgram.wordStore_update,ListRegisterProgram.wordStore_update]
  rfl

theorem widen {k B H t s out} (p : Routine k) (run : p.Returns B s t out) (le : B≤H) :
    p.Returns H s t out := by
  obtain ⟨q,done_,tr⟩ := run
  exact ⟨q,done_,NativeStack.widenRun tr le⟩

end Ssc.StackCode.Workflow


