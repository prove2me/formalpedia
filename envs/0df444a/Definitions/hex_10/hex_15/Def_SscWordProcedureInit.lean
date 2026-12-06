-- Prove2me | Definitions.hex_10.hex_15.Def_SscWordProcedureInit
-- name    : SscWordProcedureInit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:57.048607+00:00
-- url     : https://prove2.me/theorems/10155793-ca22-5f43-bccc-b165fd048921
-- title:
--   Reusable register procedures
-- statement:
--   The compiler initializes local registers, passes a fixed tuple of arguments, and reads one result after a polynomial-time procedure.

import Definitions.hex_6b.hex_e7.Def_SscWordProcedureOps

namespace Ssc.WordCode.WordProcedure

open Resources

def initial {n : ℕ} (t : ℕ) (a : Store n) : Store (n+t) := Fin.addCases a (fun _=>[])

@[simp] theorem initialInput {n t} (a : Store n) (i : Fin n) : initial t a (visible n t i)=a i := by
  change Fin.addCases (motive:=fun _=>List Bool) a (fun _=>[]) (Fin.castAdd t i)=_
  simp

@[simp] theorem initialScratch {n t} (a : Store n) (i : Fin t) : initial t a (scratch n t i)=[] := by
  change Fin.addCases (motive:=fun _=>List Bool) a (fun _=>[]) (Fin.natAdd n i)=_
  simp

/-- Start a procedure with exactly the supplied arguments; clear all its local slots,
including when the same physical bank has just been used by another procedure. -/
def exportWord {n t w} (c : Command (n+t) w) (out : Fin (n+t)) : Operation ((n+t)+w) n :=
  let fresh : Command (n+t) w := .onVisible (eraseWork n t) (Wipe.polynomial _)
  operation (fresh.thenDo c) (visible n t) out (fun s=>c.eval (initial t s) out) (by
    intro s
    have h : fresh.eval s=initial t (s ∘ visible n t) := by
      funext j
      refine Fin.addCases (m:=n) (n:=t) (fun i=>?_) (fun i=>?_) j
      · exact (eraseVisible s i).trans (initialInput (t:=t) (s ∘ visible n t) i).symm
      · exact (eraseScratch s i).trans (initialScratch (t:=t) (s ∘ visible n t) i).symm
    change c.eval (fresh.eval s) out=_
    rw [h])

theorem unaryStore (s : Store 1) : s= ![s 0] := by funext i; fin_cases i; rfl

def unaryOp {w} (p : Operation w 1) : Operation w 1 where
  input := p.input
  output := p.output
  body := p.body
  eval s := p.eval ![s 0]
  polynomial := p.polynomial
  correct s := (p.correct s).trans (congrArg p.eval (unaryStore (s ∘ p.input)))

end Ssc.WordCode.WordProcedure


