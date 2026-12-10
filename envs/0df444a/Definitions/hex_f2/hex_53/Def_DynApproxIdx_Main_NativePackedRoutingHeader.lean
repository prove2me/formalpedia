-- Prove2me | Definitions.hex_f2.hex_53.Def_DynApproxIdx_Main_NativePackedRoutingHeader
-- name    : DynApproxIdx_Main_NativePackedRoutingHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:09:42.53995+00:00
-- url     : https://prove2.me/theorems/f253d708-b293-55e4-b52b-7ea334dc318f
-- title:
--   Initialize the packed routing arena from its base and group size
-- statement:
--   Ten physical stores compute all fixed offsets in the packed routing header. The input group and regions beyond the header are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_09.hex_e4.Def_DynApproxIdx_Main_NativePackedSymbolRouting

namespace DynApproxIdx.Main.NativePackedRoutingHeader
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativePackedSymbolRouting (arenaEnd layout)

inductive Value where
  | count
  | pointer (offset factor : ℕ)
  deriving DecidableEq

def Value.number : Value → ℕ → ℕ → ℕ
  | .count,_,n => n
  | .pointer offset factor,g,n => g+offset+factor*n

def Value.expr : Value → Expr
  | .count => reg 9
  | .pointer offset factor => reg 47+Expr.lit offset+Expr.lit factor*reg 9

structure Field where
  offset : ℕ
  value : Value
  deriving DecidableEq

def fields : List Field :=
  [⟨13,.pointer 36 1⟩,⟨14,.pointer 36 2⟩,⟨15,.count⟩,⟨25,.count⟩,⟨30,.pointer 36 0⟩,
   ⟨31,.pointer 36 3⟩,⟨32,.count⟩,⟨33,.pointer 36 4⟩,⟨34,.pointer 36 7⟩,⟨35,.pointer 45 13⟩]

def Field.command (f : Field) := Cmd.store (reg 47+Expr.lit f.offset) f.value.expr
def program := cmds (fields.map Field.command)

def Spec : Prop :=
  (∀ (R g n : ℕ) (s : NatState),128 ≤ g → arenaEnd g n < R → s.mem 47=g → s.mem 9=n →
    ∃ d,BEval R program s 10 d ∧ layout g n d ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j < g+13 ∨ g+36 ≤ j → d.mem j=s.mem j) ∧
      ∀ j,(∀ f∈fields,j≠g+f.offset) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativePackedRoutingHeader


