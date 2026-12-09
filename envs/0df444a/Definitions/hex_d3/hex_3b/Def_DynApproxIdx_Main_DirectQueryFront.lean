-- Prove2me | Definitions.hex_d3.hex_3b.Def_DynApproxIdx_Main_DirectQueryFront
-- name    : DynApproxIdx_Main_DirectQueryFront
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:29:08.870147+00:00
-- url     : https://prove2.me/theorems/d33bb203-f371-5dc9-987e-74ebe9b07186
-- title:
--   Native query-tag dispatch and direct reporting for the fixed-scale dynamic index
-- statement:
--   After the operation dispatcher reads the query tag, an embedded segment reads the pattern length. It tests the text length and error bound to reject an overlong Hamming or edit pattern, or to choose the exact initial interval of answers for a short pattern. Other patterns retain every pending letter and control transfers to the residual search. In direct cases the segment consumes all letters and emits one or all positions according to the actual query tag.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Query algorithm, p. 46 (PDF p. 48), lines 1881–91. Native integer-alphabet query front end for the online word-RAM formalization.

import Definitions.hex_64.hex_36.Def_DynApproxIdx_Main_DirectQueryRAM

namespace DynApproxIdx.Main

/-- Dispatch after the operation's tag was read. Registers 4,5,6 contain the tag,
current text length, and error bound. Read the pattern length. An oversize query
has zero answers; a short pattern has the appropriate prefix of answers. Other
queries jump to residual with all letters still pending. -/
def directHeader (entry residual : ℕ) : DynBrooks.Program :=
  [.read 0, .one 2, .add 8 2 2, .add 9 8 8, .sub 7 4 9, .bltz 7 (entry+13),
   .add 1 5 6, .sub 7 1 0, .bltz 7 (entry+19), .sub 7 6 0, .bltz 7 residual,
   .add 1 5 2, .jmp (entry+21), .sub 1 5 0, .bltz 1 (entry+19), .sub 7 6 0,
   .bltz 7 residual, .add 1 1 2, .jmp (entry+21), .sub 1 2 2, .jmp (entry+26),
   .band 7 4 2, .sub 7 7 2, .bltz 7 (entry+25), .jmp (entry+26), .one 1]

/-- The complete native direct-case front end, including consumption of the
pattern and output of the one/all answer. The host supplies the residual code. -/
def directQueryFront (entry residual : ℕ) : DynBrooks.Program :=
  directHeader entry residual ++ directStream (entry+26)

/-- Instruction-level specification, including arbitrary surrounding memory,
any word width supporting the input and counters, and any trailing input.
Registers 4,5,6 and all cells from 10 onwards are protected. -/
def DirectQueryFrontSpec : Prop :=
  ∀ (R : DynBrooks.Program) (entry residual : ℕ),
    (∀ i < 34, R[entry+i]? = (directQueryFront entry residual)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : DynBrooks.Config w) (k : ℕ)
      (T P tail : List ℕ) (κ : QKind),
      6 < 2^(w-1) → P.length < 2^(w-1) → T.length+k+1 < 2^(w-1) → c.pc = entry →
      c.mem 4 = BitVec.ofNat w (2+κ.code) → c.mem 5 = BitVec.ofNat w T.length →
      c.mem 6 = BitVec.ofNat w k → c.input = P.length :: (P ++ tail) →
      let count := directCount k T.length P.length κ
      ∃ n ≤ 30+4*(P.length+count.getD 0),
        let d := DynBrooks.run R ω c n
        (match count with
         | none => d.pc=residual ∧ d.mem 0=BitVec.ofNat w P.length ∧
                   d.input=P++tail ∧ d.output=c.output
         | some q => d.pc=entry+34 ∧ d.input=tail ∧
                   d.output=c.output++(List.range q).reverse ∧ AnswerOK k P T (List.range q).reverse κ) ∧
        (∀ z<n, ¬DynBrooks.IsCompleted R (DynBrooks.run R ω c z)) ∧
        ∀ z≤n, let v := DynBrooks.run R ω c z
          v.coinPos=c.coinPos ∧
          (∀ r, r=4 ∨ r=5 ∨ r=6 ∨ 10≤r → v.mem r=c.mem r) ∧ usedCells v ≤ usedCells c+10

end DynApproxIdx.Main


