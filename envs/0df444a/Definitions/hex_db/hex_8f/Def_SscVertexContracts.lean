-- Prove2me | Definitions.hex_db.hex_8f.Def_SscVertexContracts
-- name    : SscVertexContracts
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:28.658674+00:00
-- url     : https://prove2.me/theorems/db8f5402-b088-58f9-9ee6-97e1082dc723
-- title:
--   Vertex-call semantics
-- statement:
--   Specify the exact returned coefficient, next cursor, preserved inputs and scratch-space state.

import Definitions.hex_cd.hex_88.Def_SscVertexCall

namespace Ssc.D1.VertexCall

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

noncomputable def encodedValue {d k} (I : D1.Input) (entry : Entry I) (word : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) word).Monic) (q : ℕ) (tag : VertexRecord I.left I.right d k) (bits : List Bool) :=
  (TapeCodec.block d k q).write (RingCode.encodeTower d k mon q (towerTransfer (residueHom q)
    (wordPolynomial word) (k+1) (value I entry word mon tag bits)))

def Runs (p : Routine (Size+3)) (S T : ℕ) (s : Store Size) (tail val : List Bool) : Prop :=
  ∃ (t : ℕ) (out : Store Size), t≤T ∧ p.Returns S (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
    Output s out tail val

theorem returned {v} (L : WordCall.Layout v 9 Size) (ao : L.outer=arg) (cur val : Fin v)
    (ports_ : L.outputs=[(0,cur),(7,val)]) (s : Store Size) (o : Store v) (tail bits : List Bool)
    (next : o cur=tail) (answer : o val=bits) : Output s (WordCall.returned L s o) tail bits := by
  have at_ (j : Fin 9) : WordCall.returned L s o (arg j)=(Wiring.lookup j [(0,cur),(7,val)]).elim (s (arg j)) o := by
    simpa only [ao,ports_] using WordCall.fields L s o j
  refine ⟨(at_ 0).trans next,(at_ 7).trans answer,?_,?_⟩
  · intro j a b; simpa only [Wiring.lookup,if_neg a,if_neg b,Option.elim_none] using at_ j
  · intro j h
    apply WordCall.cleared
    intro bad; obtain ⟨i,_,eq⟩ := List.mem_map.mp bad
    exact h ⟨i,ao ▸ eq⟩

theorem contextAfter {n d k q} {I : D1.Input} {word : Fin (d+1)→Bool} {x : Fin n→Bool} {s : Store Size}
    (h : InputWords I word x k q s) : InputWords I word x k q (probe.proc.result s) :=
  ⟨(probeFrame s 1).trans h.assignment,(probeFrame s 2).trans h.network,(probeFrame s 3).trans h.modulus,
    (congrArg List.length (probeFrame s 4)).trans h.truncation,(congrArg List.length (probeFrame s 5)).trans h.current,
    (congrArg List.length (probeFrame s 6)).trans h.source,(congrArg List.length (probeFrame s 8)).trans h.row⟩

theorem afterProbe {s out : Store Size} {tail val : List Bool} (h : Output (probe.proc.result s) out tail val) :
    Output s out tail val := ⟨h.cursor,h.coefficient,fun i a b=>(h.frame i a b).trans (probeFrame s i),h.cleared⟩

theorem originalFrozen {d k} (I : D1.Input) (entry : Entry I) (word : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) word).Monic) (i : Vertex I) (bits : List Bool) :
    value I entry word mon (OriginalFetch.tag I d k i) bits=freezeEntry mon (k+1) I.prec
      (intoTower (integralModulus (wordPolynomial word) (ZMod (2^I.prec))) (k+1) (entry i bits)) := by cases i <;> rfl

end Ssc.D1.VertexCall


