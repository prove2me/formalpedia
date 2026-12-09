-- Prove2me | Definitions.hex_59.hex_e6.Def_DynApproxIdx_Main_NativeRunContext
-- name    : DynApproxIdx_Main_NativeRunContext
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:23:51.029413+00:00
-- url     : https://prove2.me/theorems/59e69ddd-dd75-5142-ae58-e5b6d4793b1f
-- title:
--   Physical run-boundary table and relocatable context lookup
-- statement:
--   The true run rank of a physical token, the original-letter endpoints scanned once per actual run, and a relocatable 16-instruction word-RAM callback reading two entries of this table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7 and 9. Native original-letter boundaries for the local strings indexed by a physical parse anchor.

import Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext
import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine

namespace DynApproxIdx.Main

/-- Zero-based run index of a physical token; at the one-past-end sentinel this equals
the total number of nonempty runs. -/
def tokenRunRank (s : List ParseSymbol) (i : ℕ) := (tokenRunChanges s 0 i).card

/-- Token index of the first token of run r, with the sentinel at the end. -/
def tokenRunBegin (s : List ParseSymbol) (r : ℕ) :=
  ((Finset.range s.length).filter (fun i => tokenRunRank s i < r)).card

/-- The RAM array of original-letter boundaries indexed by run, including the final sentinel. -/
def RunBoundaryStored {w : ℕ} (M : ℕ → BitVec w) (base : ℕ) (s : List ParseSymbol) :=
  ∀ r ≤ tokenRunRank s s.length,
    M (base+r)=BitVec.ofNat w (fragmentSpelling (s.take (tokenRunBegin s r))).length

/-- Scan each token once, adding its raw spelling length; emit the accumulated
offset at every actual run end, including the final one. -/
def scanRunBoundaryWords (off : ℕ) : List ParseSymbol → List ℕ
  | [] => []
  | x::xs =>
    let e := off+x.spell.length
    if xs.head?=some x then scanRunBoundaryWords e xs
    else e::scanRunBoundaryWords e xs

def runBoundaryWords (s : List ParseSymbol) := 0::scanRunBoundaryWords 0 s

/-- The relocatable callback takes the token's run index, the context radius, the number
of runs, and the raw-boundary table base in registers 0 through 3. Registers 5 and 6
return the left and exclusive right raw boundaries. -/
def runContextProgram (r e done : ℕ) : DynBrooks.Program :=
  [.one (r+4), .sub (r+5) (r+0) (r+1), .bltz (r+5) (e+4), .jmp (e+5),
   .sub (r+5) (r+4) (r+4), .add (r+5) (r+3) (r+5), .load (r+5) (r+5),
   .add (r+6) (r+0) (r+1), .add (r+6) (r+6) (r+4), .sub (r+7) (r+2) (r+6),
   .bltz (r+7) (e+13), .add (r+6) (r+3) (r+6), .jmp (e+14), .add (r+6) (r+3) (r+2),
   .load (r+6) (r+6), .jmp done]

end DynApproxIdx.Main


