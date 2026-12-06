-- Prove2me | Definitions.hex_7c.hex_8d.Def_SscOriginalFetch
-- name    : SscOriginalFetch
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:24.310709+00:00
-- url     : https://prove2.me/theorems/7c8d9b31-dd4f-539c-9936-4105ef0b936f
-- title:
--   Linking a vertex lookup to the native evaluator
-- statement:
--   A two-stage instruction table reads a vertex in a recursive graph and calls the supplied entry TM, retaining the network and assignment for later vertices.

import Definitions.hex_cf.hex_cf.Def_SscOriginalQuery
import Definitions.hex_94.hex_82.Def_SscPortGatherBounds
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords
import Definitions.hex_1f.hex_a4.Def_SscWorkflowRoutines

namespace Ssc.D1.OriginalFetch

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow

/-- Register one retains the original encoded network and register eleven retains the
assignment of the current recursive graph. The two stages share the row stream on port zero. -/
def inputs : Fin 8 ↪ Fin 16 := ⟨![0,11,2,12,13,14,15,9],by decide⟩
def gather := Allocation.place inputs PortGather.program
def prepare : Block 16 := seq gather OriginalQuery.program

def tag (I : Input) (d k : ℕ) : Vertex I → VertexRecord I.left I.right d k
  | .inl i => .left i
  | .inr i => .right i

def parts {q} (M : Machine q) : Bool → Routine 19
  | false => Workflow.word prepare.proc
  | true => Workflow.native OriginalQuery.nativePorts M

def route : Bool → Route 19 Bool
  | false => .go (some true)
  | true => .go none

def routine {q} (M : Machine q) : Routine 19 where
  State := Control (parts M)
  code := table (parts M) route
  entry := enter (parts M) (some false)

theorem polynomial : Poly prepare := poly_seq (Allocation.polynomial inputs PortGather.polynomial) OriginalQuery.polynomial

theorem keepsAssignment (s : Store 16) : prepare.proc.result s 11=s 11 := by
  have w := PortGather.program.frame 1 (by decide) (s ∘ inputs)
  have h := Allocation.atPort inputs s (PortGather.program.proc.result (s ∘ inputs)) 1
  change gather.proc.result s 11=_ at h
  exact (OriginalQuery.program.frame 11 (by decide) _).trans (h.trans w)

theorem keepsNetwork (s : Store 16) : prepare.proc.result s 1=s 1 :=
  (OriginalQuery.program.frame 1 (by decide) (gather.proc.result s)).trans (gather.frame 1 (by decide) s)

end Ssc.D1.OriginalFetch


