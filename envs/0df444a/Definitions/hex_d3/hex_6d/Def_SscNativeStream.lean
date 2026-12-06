-- Prove2me | Definitions.hex_d3.hex_6d.Def_SscNativeStream
-- name    : SscNativeStream
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:19.225243+00:00
-- url     : https://prove2.me/theorems/d36d4547-adf6-5c76-9d24-e383c4c15faf
-- title:
--   Execute a stream callback
-- statement:
--   A finite instruction loop visits each remaining record and observes the unary count.

import Definitions.hex_18.hex_2c.Def_SscWorkflowSequence

namespace Ssc.StackCode.Workflow.Stream

open WordCode WordCode.Resources OAI.Algorithms.SubexponentialSAT

def parts {v} (body : Routine (v+3)) : Bool→Routine (v+3)
  | false => word (Block.skip (v:=v)).proc
  | true => body

def route {v} (count : Fin v) : Bool→Route (v+3) Bool
  | false => .test (ListRegisterProgram.port count) none (some true) (some true)
  | true => .go (some false)

def routine {v} (count : Fin v) (body : Routine (v+3)) := linked (parts body) (route count) false

theorem more {v} (i : Fin v) (s : Store v) (h : s i≠[]) :
    (route i false).select (ListRegisterProgram.wordStore s)=some true := by
  cases w : s i with
  | nil => exact False.elim (h w)
  | cons b bs => cases b <;> simp [route,Route.select,w]

theorem done_ {v} (i : Fin v) (s : Store v) (h : s i=[]) :
    (route i false).select (ListRegisterProgram.wordStore s)=none := by simp [route,Route.select,h]

end Ssc.StackCode.Workflow.Stream


