-- Prove2me | Definitions.hex_f6.hex_b0.Def_DynApproxIdx_Main_NativeSideRequestInput
-- name    : DynApproxIdx_Main_NativeSideRequestInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:37:12.708524+00:00
-- url     : https://prove2.me/theorems/f6b0a705-e293-53c2-a01f-8ff1968ef8e4
-- title:
--   Produce the compact packet list for partition choices
-- statement:
--   The RAM prepares exactly the identifiers from both input slabs and the two optional clipped endpoints. Packet widths and multiplicities are taken from the physical descriptors without expanding a repeated run.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Partition preparation for shared substring recompression.

import Definitions.hex_64.hex_a4.Def_DynApproxIdx_Main_NativeAllQuerySides
import Definitions.hex_a8.hex_6f.Def_DynApproxIdx_Main_NativeSubstringPassInput

namespace DynApproxIdx.Main.NativeSideRequestInput
open DynBrooks RangeTree.RAM NativeSubstringPassInput NativeNumericFormation

def program := NativeSubstringPassInput.program Pass.runs

def Input (g : Plan) (w : ℕ→ℕ) (s : NatState) :=
  s.mem 47=g.widthBase ∧ s.mem 46=g.sideBase ∧ s.mem 30=g.leftBase ∧ s.mem 29=g.leftBase+6*g.leftIds.length ∧
  s.mem 33=g.rightBase ∧ s.mem 32=g.rightBase+6*g.rightIds.length ∧ s.mem 35=g.dst ∧
  Handles s.mem g.leftBase g.leftIds ∧ Handles s.mem g.rightBase g.rightIds ∧ EndRegs s 52 51 g.leftEnd ∧ EndRegs s 56 55 g.rightEnd ∧
  ∀b∈g.items,s.mem (g.widthBase+b.1)=w b.1 ∧ s.mem (g.sideBase+b.1)≤1

def Spec := ∀ (σ w : ℕ) (g : Plan) (width : ℕ→ℕ) (s : NatState) (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),
  g.good (cap σ) width → Input g width s → 8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  At P pc (program.emit.code pc) → c.pc=pc → Matches s (view c) →
  ∃ k,k≤(program.emit.size+2)*(6*g.items.length+4) ∧ let d:=run P ω c k
    d.pc=pc+program.emit.size ∧ (d.mem 35).toNat=g.dst+3*g.items.length ∧
    NativeAllQuerySides.packAt d.mem g.dst (g.items.map Prod.fst) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀j,j<64 → j∉({30,33,35} : Finset ℕ) → d.mem j=c.mem j) ∧
    (∀j,128 ≤ j → (j < g.dst ∨ g.dst+3*g.items.length ≤ j) → d.mem j=c.mem j) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,(run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.NativeSideRequestInput


