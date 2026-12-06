-- Prove2me | Definitions.hex_1a.hex_4e.Def_SscWordProcedureField
-- name    : SscWordProcedureField
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:42.788851+00:00
-- url     : https://prove2.me/theorems/1a4e6c94-2ece-57f2-af36-da4bdb052dd8
-- title:
--   Bounded-width accumulation
-- statement:
--   A counted loop may append a fixed number of fields per step, while retaining a polynomial bound on actual execution.

import Definitions.hex_96.hex_2d.Def_SscWordProcedureLoop
import Definitions.hex_d2.hex_f3.Def_SscFieldGrowth

namespace Ssc.WordCode.WordProcedure

open Resources

/-- A counted loop can add a fixed number of words of the caller's protected width per round. -/
def countedFields {v w} (i span : Fin v) (sep : span≠i) (c : Command v w) (keep : ∀s,c.eval s i=s i)
    (fixed : ∀s,c.eval s span=s span) (g : ℕ) (bound : ∀B s,2≤B → Fits s B → Fits (c.eval s) (B+g*(s span).length)) : Command v w where
  code := countedCode i c keep
  eval s := iterate i c.eval (s i) s
  result s := (iterations i c keep _ s rfl).1
  released s := (iterations i c keep _ s rfl).2
  polynomial := by
    let j := visible v w i
    let m := visible v w span
    let b := guarded i c keep
    have h : m≠j := (visible v w).injective.ne sep
    apply poly_fields j b _ m h (fun s=>(congrFun (c.result s) span).trans (fixed (s ∘ visible v w))) g c.polynomial
    intro B s δ fits t
    refine Fin.addCases (m:=v) (n:=w) (fun a=>?_) (fun a=>?_) t
    · have result := congrFun (c.result s) a
      change (c.code.proc.result s (visible v w a)).length≤_
      change c.code.proc.result s (visible v w a)=_ at result
      rw [result]; exact bound B (s ∘ visible v w) δ (fun z=>fits _) a
    · exact (c.released s a).trans ((fits _).trans (Nat.le_add_right ..))

end Ssc.WordCode.WordProcedure


