-- Prove2me | Definitions.hex_a7.hex_b4.Def_SscWordInstructions
-- name    : SscWordInstructions
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:40.353125+00:00
-- url     : https://prove2.me/theorems/a7b45b4e-73d3-59be-bf6e-9f3f8ddb7d3a
-- title:
--   Compiling operations on visible registers
-- statement:
--   A finite sequence of total word operations runs on the ring program's public registers according to its sequential interpretation and preserves the ring settings.

import Definitions.hex_1f.hex_14.Def_SscParsingPrimitives

namespace Ssc.D1.WordPlan

open WordCode WordCode.Block WordCode.Resources WordRing CoefficientProgram

/-- A word-only instruction has a total action on the visible registers. It shares
the same finite code generator and scratch bank as the ring instructions. -/
structure WordOp where
  primitive : BinaryWord.Primitive
  dst : Reg
  left : Reg
  right : Reg

def WordOp.compile (x : WordOp) : Cmd := .bits x.primitive x.dst x.left x.right

def WordOp.eval (x : WordOp) (v : View) : View :=
  Function.update v x.dst (x.primitive.eval (v x.left) (v x.right))

def simulate (steps : List WordOp) (v : View) := steps.foldl (fun a i=>i.eval a) v

def words {v} (K : Kernel v) (steps : List WordOp) := program K (steps.map WordOp.compile)

private theorem wordTrace {A} (ops : RingCode A) (enc : A→List Bool) (ops_ : List WordOp) (view : View) :
    Trace ops enc view (ops_.map WordOp.compile) (simulate ops_ view) := by
  induction ops_ generalizing view with
  | nil => exact .nil _
  | cons a xs ih => exact .cons (.bits ..) (ih (a.eval view))

theorem wordRun {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (steps : List WordOp) (s : Store (v+32))
    (config : Agrees K.settings (s ∘ internal v) params) :
    Represents K params ((words K steps).proc.result s) (simulate steps (s ∘ publicPort v)) :=
  sound K params ops enc valid ⟨fun _=>rfl,config⟩ (wordTrace ops enc steps _)

theorem wordStable {v} (K : Kernel v) (steps : List WordOp) (all_ : ∀x∈steps,Stable x.primitive.code) : Stable (words K steps) := by
  induction steps with
  | nil => exact stable_skip
  | cons a xs ih =>
    exact growth_seq (bitsStable K a.primitive (all_ a (by simp)) a.dst a.left a.right)
      (ih (fun x hx=>all_ x (by simp [hx])))

theorem wordWrites {v} (K : Kernel v) (steps : List WordOp) (j : Reg) :
    publicPort v j∈(words K steps).writes ↔ j∈steps.map WordOp.dst := by
  rw [words,modified,List.map_map]
  rfl

end Ssc.D1.WordPlan


