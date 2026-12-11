-- Prove2me | Definitions.hex_23.hex_b4.Def_ZF209Chunk51_g2u
-- name    : ZF209Chunk51_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:44:06.403043+00:00
-- url     : https://prove2.me/theorems/23b46ee3-585e-5ea8-9285-e1aa25afa3cb
-- title:
--   ZF209Chunk51_g2u
-- statement:
--   ZF209Chunk51_g2u is the next chunk in the ZF209 development, importing the published ZF209Chunk50_g2u module together with the published AesopInit, 47r2_g2u, 48_g2u and 49_g2u modules and Std. It contains the native-source instruction graph, source-tree data, native program graph, history and run units, and the residual transfer loop, continuing the section-boundary decomposition for server-feasible verification.
-- source:
--   Local ZF209 development chunk 51 (wave6 zf209 lane); see ZF209Chunk51 metadata.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
public import Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
public import Definitions.hex_ef.hex_c7.Def_ZF209Chunk49_g2u
public import Definitions.hex_63.hex_5b.Def_ZF209Chunk50_g2u
public import Std

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: ModelNativeInstructionGraph (from ProofSources/ModelNativeInstructionGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def oldIndex (j:Fin 9) : Fin 20 := ⟨j.val+2,by omega⟩
def newIndex (j:Fin 9) : Fin 20 := ⟨j.val+11,by omega⟩
def slotGraph (φ:ArithmeticSemisentence 2) (j:Fin 9) : ArithmeticSemisentence 20 :=
 Rew.bind ![Semiterm.bvar (newIndex j),Semiterm.bvar (oldIndex j)] Semiterm.fvar ▹ φ
def allRegs (f:Fin 9→ArithmeticSemisentence 20) : ArithmeticSemisentence 20 :=
 (List.finRange 9).foldr (fun j rest=>f j ⋏ rest) ⊤
lemma allRegs_eval (f:Fin 9→ArithmeticSemisentence 20) (v:Fin 20→M) :
 (allRegs f).Evalb v ↔ ∀j,(f j).Evalb v := by
 have aux (xs:List (Fin 9)) :
  (xs.foldr (fun j rest=>f j ⋏ rest) ⊤).Evalb v ↔ ∀j∈xs,(f j).Evalb v := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]
 simpa [allRegs] using aux (List.finRange 9)
def sameRegs : ArithmeticSemisentence 20 := allRegs (slotGraph (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]))
def incRegs (r:Nat) : ArithmeticSemisentence 20 :=
 allRegs (fun j=>slotGraph (if j.val=r then (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)])]) else (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])) j)
def decRegs (r:Nat) : ArithmeticSemisentence 20 :=
 allRegs (fun j=>slotGraph (if j.val=r then predecessorGraph.val else (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])) j)
def pcGraph (k:Nat) : ArithmeticSemisentence 20 := (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral k)])
def zeroReg (r:Nat) : ArithmeticSemisentence 20 :=
 Rew.bind (fun _:Fin 1=>FFL.FirstOrder.Semiterm.bvar (oldIndex (registerIndex r))) Semiterm.fvar ▹ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]):ArithmeticSemisentence 1)
def instructionGraph (i:Instruction) : ArithmeticSemisentence 20 :=
 match i with
 | .inc r k => pcGraph k ⋏ incRegs r
 | .dec r z p => (zeroReg r ⋏ pcGraph z ⋏ sameRegs) ⋎ (∼zeroReg r ⋏ pcGraph p ⋏ decRegs r)
 | .jump k => pcGraph k ⋏ sameRegs
 | .halt => ⊥
lemma slotGraph_eval (φ:ArithmeticSemisentence 2) (j:Fin 9) (v:Fin 20→M) :
 (slotGraph φ j).Evalb v ↔ φ.Evalb ![v (newIndex j),v (oldIndex j)] := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [hv,slotGraph,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq]
lemma instructionGraph_eval (i:Instruction) (v:Fin 20→M) :
 (instructionGraph i).Evalb v ↔
 execute i ⟨v 1,fun j=>v (oldIndex j)⟩=some ⟨v 0,fun j=>v (newIndex j)⟩ := by
 have hs : (sameRegs).Evalb v ↔ (fun j=>v (newIndex j))=(fun j=>v (oldIndex j)) := by
  simp [sameRegs,allRegs_eval,slotGraph_eval,funext_iff]
 have hi (r:Nat) : (incRegs r).Evalb v ↔ (fun j=>v (newIndex j))=(fun j=>if j.val=r then v (oldIndex j)+1 else v (oldIndex j)) := by
  simp only [incRegs,allRegs_eval,slotGraph_eval,funext_iff]
  apply forall_congr'; intro j; split <;> simp_all
 have hd (r:Nat) : (decRegs r).Evalb v ↔ (fun j=>v (newIndex j))=(fun j=>if j.val=r then modelPredecessor (v (oldIndex j)) else v (oldIndex j)) := by
  simp only [decRegs,allRegs_eval,slotGraph_eval,funext_iff]
  apply forall_congr'; intro j; split
  · exact predecessorGraph_value _ _
  · simp_all
 have hz (r:Nat) : (zeroReg r).Evalb v ↔ v (oldIndex (registerIndex r))=0 := by
  simp [zeroReg,Semiformula.eval_rew,Function.comp_def,Matrix.empty_eq]
 cases i with
 | inc r k => simp [instructionGraph,pcGraph,hi,execute,numeral_eq_natCast,State.mk.injEq,eq_comm]
 | jump k => simp [instructionGraph,pcGraph,hs,execute,numeral_eq_natCast,State.mk.injEq,eq_comm]
 | halt => simp [instructionGraph,execute]
 | dec r z p =>
   by_cases h:v (oldIndex (registerIndex r))=0 <;>
    simp [instructionGraph,pcGraph,hz,hs,hd,execute,numeral_eq_natCast,State.mk.injEq,h,eq_comm]
end ZF209.NativeSource
end

section
/-! unit: M209.SourceTreeDefinitions (from ProofSources/M209/SourceTreeDefinitions.lean) -/
section
namespace M209.Source.TreeSource

inductive Primitive where
  | inc (logicalRegister : Nat)
  | dec (logicalRegister : Nat)
  | breakTo (depth : Nat)
  | continueTo (depth : Nat)
  | halt
  deriving DecidableEq, Repr

/-- Counts are redundant annotations. `wellFormed` checks every annotation,
so fast ordinal lookup cannot silently change the source-tree meaning. -/
inductive Tree where
  | leaf (op : Primitive)
  | node (leafCount : Nat) (left right : Tree)
  deriving Repr

def size : Tree → Nat
  | .leaf _ => 1
  | .node n _ _ => n

def primitiveValid : Primitive → Bool
  | .inc r | .dec r => r < 9
  | .breakTo n | .continueTo n => 0 < n
  | .halt => true

def wellFormed : Tree → Bool
  | .leaf op => primitiveValid op
  | .node n l r => n == size l + size r && wellFormed l && wellFormed r

def nthSite (t : Tree) (i : Nat) (pre : List Bool := []) : Option (List Bool × Primitive) :=
  match t with
  | .leaf op => if i = 0 then some (pre,op) else none
  | .node _ l r =>
    if i < size l then nthSite l i (pre ++ [false])
    else nthSite r (i-size l) (pre ++ [true])

/-- Prefix lookup returns the first leaf under that source prefix. At a leaf,
remaining zero padding denotes that same leftmost leaf, as in the source machine. -/
def locate (t : Tree) (path : List Bool) (base : Nat := 0) : Option Nat :=
  match path,t with
  | [], _ => some base
  | _, .leaf _ => if path.all (! ·) then some base else none
  | false :: p, .node _ l _ => locate l p base
  | true :: p, .node _ l r => locate r p (base+size l)

def successorRev : List Bool → Option (List Bool)
  | [] => none
  | false :: p => some (true :: p)
  | true :: p => (successorRev p).map (false :: ·)

def successor (path : List Bool) : Option (List Bool) :=
  (successorRev path.reverse).map List.reverse

def cutRev (edge : Bool) : Nat → List Bool → Option (List Bool)
  | 0,p => some p
  | _+1,[] => none
  | n+1,b::p => if b = edge then cutRev edge n p else cutRev edge (n+1) p

def cut (path : List Bool) (edge : Bool) (depth : Nat) : Option (List Bool) :=
  (cutRev edge depth path.reverse).map List.reverse

def after (t : Tree) (path : List Bool) : Option Nat :=
  (successor path).bind (locate t ·)

def physicalRegister (r : Nat) : Nat :=
  match r with
  | 0 => 6 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 3
  | 5 => 7 | 6 => 8 | 7 => 5 | _ => 1

def resolveSite (tree : Tree) (site : List Bool × Primitive) : Option Instruction :=
  let (path,op) := site
  match op with
  | .inc r => (after tree path).map (.inc (physicalRegister r))
  | .dec r => do
    let scope ← cut path false 1
    let zeroes ← after tree scope
    let positive ← after tree path
    return .dec (physicalRegister r) zeroes positive
  | .breakTo depth => do
    let scope ← cut path false depth
    let target ← after tree scope
    return .jump target
  | .continueTo depth => do
    let scope ← cut path true depth
    let target ← locate tree scope
    return .jump target
  | .halt => some .halt

def resolve (tree : Tree) (i : Nat) : Option Instruction :=
  (nthSite tree i).bind (resolveSite tree)

def treePath (tree : Tree) (i : Nat) : List Bool :=
  ((nthSite tree i).map Prod.fst).getD []
end M209.Source.TreeSource
end

section
/-! unit: M209.SourceTreeData (from ProofSources/M209/SourceTreeData.lean) -/
section
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000
namespace M209.Source.TreeSource
def node0 : Tree := .leaf (.dec 5)
def node1 : Tree := .leaf (.dec 6)
def node2 : Tree := .leaf (.continueTo 2)
def node3 : Tree := .node 2 node1 node2
def node4 : Tree := .leaf (.breakTo 1)
def node5 : Tree := .node 3 node3 node4
def node6 : Tree := .node 4 node0 node5
def node7 : Tree := .node 5 node6 node1
def node8 : Tree := .leaf (.continueTo 1)
def node9 : Tree := .node 2 node0 node8
def node10 : Tree := .node 5 node9 node5
def node11 : Tree := .node 10 node7 node10
def node12 : Tree := .leaf .halt
def node13 : Tree := .node 11 node11 node12
def node14 : Tree := .leaf (.dec 2)
def node15 : Tree := .leaf (.inc 7)
def node16 : Tree := .node 2 node1 node4
def node17 : Tree := .leaf (.dec 7)
def node18 : Tree := .leaf (.inc 6)
def node19 : Tree := .node 2 node18 node2
def node20 : Tree := .node 3 node17 node19
def node21 : Tree := .node 5 node16 node20
def node22 : Tree := .leaf (.continueTo 3)
def node23 : Tree := .node 6 node21 node22
def node24 : Tree := .node 7 node15 node23
def node25 : Tree := .node 8 node14 node24
def node26 : Tree := .leaf (.inc 2)
def node27 : Tree := .node 2 node26 node2
def node28 : Tree := .node 3 node17 node27
def node29 : Tree := .node 11 node25 node28
def node30 : Tree := .leaf (.inc 5)
def node31 : Tree := .node 2 node30 node2
def node32 : Tree := .node 3 node1 node31
def node33 : Tree := .node 14 node29 node32
def node34 : Tree := .node 25 node13 node33
def node35 : Tree := .leaf (.dec 8)
def node36 : Tree := .node 2 node35 node4
def node37 : Tree := .leaf (.dec 0)
def node38 : Tree := .leaf (.inc 8)
def node39 : Tree := .node 2 node18 node22
def node40 : Tree := .node 3 node38 node39
def node41 : Tree := .node 4 node37 node40
def node42 : Tree := .leaf (.inc 0)
def node43 : Tree := .node 3 node42 node3
def node44 : Tree := .node 7 node41 node43
def node45 : Tree := .node 9 node36 node44
def node46 : Tree := .node 8 node35 node24
def node47 : Tree := .node 2 node38 node2
def node48 : Tree := .node 3 node17 node47
def node49 : Tree := .node 11 node46 node48
def node50 : Tree := .leaf (.inc 3)
def node51 : Tree := .node 2 node50 node2
def node52 : Tree := .node 3 node1 node51
def node53 : Tree := .node 14 node49 node52
def node54 : Tree := .node 23 node45 node53
def node55 : Tree := .leaf (.dec 3)
def node56 : Tree := .leaf (.dec 1)
def node57 : Tree := .node 3 node56 node19
def node58 : Tree := .leaf (.inc 1)
def node59 : Tree := .node 2 node58 node2
def node60 : Tree := .node 3 node14 node59
def node61 : Tree := .node 3 node15 node39
def node62 : Tree := .node 4 node56 node61
def node63 : Tree := .node 3 node1 node59
def node64 : Tree := .node 4 node15 node63
def node65 : Tree := .node 5 node64 node22
def node66 : Tree := .node 6 node1 node65
def node67 : Tree := .node 10 node62 node66
def node68 : Tree := .node 13 node67 node28
def node69 : Tree := .node 16 node60 node68
def node70 : Tree := .node 19 node57 node69
def node71 : Tree := .node 3 node58 node39
def node72 : Tree := .node 4 node0 node71
def node73 : Tree := .node 7 node72 node32
def node74 : Tree := .node 26 node70 node73
def node75 : Tree := .leaf (.dec 4)
def node76 : Tree := .node 4 node75 node71
def node77 : Tree := .leaf (.inc 4)
def node78 : Tree := .node 2 node77 node2
def node79 : Tree := .node 3 node1 node78
def node80 : Tree := .node 7 node76 node79
def node81 : Tree := .node 26 node70 node80
def node82 : Tree := .node 2 node58 node58
def node83 : Tree := .node 4 node82 node82
def node84 : Tree := .node 5 node83 node2
def node85 : Tree := .node 6 node17 node84
def node86 : Tree := .node 16 node67 node85
def node87 : Tree := .node 27 node29 node86
def node88 : Tree := .node 29 node87 node82
def node89 : Tree := .node 55 node81 node88
def node90 : Tree := .node 81 node74 node89
def node91 : Tree := .node 14 node49 node32
def node92 : Tree := .node 29 node79 node81
def node93 : Tree := .node 40 node49 node92
def node94 : Tree := .node 67 node93 node87
def node95 : Tree := .node 53 node74 node87
def node96 : Tree := .node 79 node81 node95
def node97 : Tree := .node 4 node55 node71
def node98 : Tree := .node 7 node97 node52
def node99 : Tree := .node 26 node70 node98
def node100 : Tree := .node 79 node99 node95
def node101 : Tree := .node 54 node87 node87
def node102 : Tree := .node 135 node101 node90
def node103 : Tree := .node 28 node58 node87
def node104 : Tree := .node 47 node70 node103
def node105 : Tree := .node 102 node89 node104
def node106 : Tree := .node 149 node104 node105
def node107 : Tree := .node 202 node106 node95
def node108 : Tree := .node 337 node102 node107
def node109 : Tree := .node 416 node100 node108
def node110 : Tree := .node 55 node99 node88
def node111 : Tree := .node 81 node74 node110
def node112 : Tree := .node 136 node89 node90
def node113 : Tree := .node 82 node110 node87
def node114 : Tree := .node 53 node81 node87
def node115 : Tree := .node 54 node114 node58
def node116 : Tree := .node 80 node74 node115
def node117 : Tree := .node 162 node113 node116
def node118 : Tree := .node 298 node112 node117
def node119 : Tree := .node 379 node111 node118
def node120 : Tree := .node 795 node109 node119
def node121 : Tree := .node 874 node96 node120
def node122 : Tree := .node 941 node94 node121
def node123 : Tree := .node 968 node87 node122
def node124 : Tree := .node 1049 node123 node111
def node125 : Tree := .node 80 node99 node115
def node126 : Tree := .node 81 node58 node125
def node127 : Tree := .node 136 node102 node58
def node128 : Tree := .node 217 node126 node127
def node129 : Tree := .node 296 node128 node100
def node130 : Tree := .node 513 node129 node128
def node131 : Tree := .node 1562 node124 node130
def node132 : Tree := .node 1588 node81 node131
def node133 : Tree := .node 229 node106 node125
def node134 : Tree := .node 1817 node132 node133
def node135 : Tree := .node 1843 node74 node134
def node136 : Tree := .node 1857 node91 node135
def node137 : Tree := .node 80 node58 node100
def node138 : Tree := .node 272 node112 node127
def node139 : Tree := .node 352 node137 node138
def node140 : Tree := .node 2209 node136 node139
def node141 : Tree := .node 2290 node140 node90
def node142 : Tree := .node 2371 node90 node141
def node143 : Tree := .node 163 node58 node117
def node144 : Tree := .node 53 node99 node87
def node145 : Tree := .node 54 node144 node58
def node146 : Tree := .node 80 node74 node145
def node147 : Tree := .node 106 node99 node125
def node148 : Tree := .node 186 node146 node147
def node149 : Tree := .node 268 node113 node148
def node150 : Tree := .node 348 node116 node149
def node151 : Tree := .node 511 node143 node150
def node152 : Tree := .node 83 node103 node110
def node153 : Tree := .node 162 node100 node152
def node154 : Tree := .node 106 node99 node146
def node155 : Tree := .node 74 node104 node87
def node156 : Tree := .node 55 node74 node88
def node157 : Tree := .node 129 node155 node156
def node158 : Tree := .node 235 node154 node157
def node159 : Tree := .node 261 node99 node158
def node160 : Tree := .node 390 node159 node157
def node161 : Tree := .node 552 node153 node160
def node162 : Tree := .node 1063 node151 node161
def node163 : Tree := .node 129 node89 node155
def node164 : Tree := .node 156 node87 node163
def node165 : Tree := .node 184 node89 node157
def node166 : Tree := .node 340 node164 node165
def node167 : Tree := .node 1403 node162 node166
def node168 : Tree := .node 101 node87 node155
def node169 : Tree := .node 183 node168 node113
def node170 : Tree := .node 74 node87 node104
def node171 : Tree := .node 4 node55 node61
def node172 : Tree := .node 78 node170 node171
def node173 : Tree := .node 2 node56 node8
def node174 : Tree := .node 12 node11 node173
def node175 : Tree := .node 3 node75 node31
def node176 : Tree := .node 6 node20 node175
def node177 : Tree := .node 13 node174 node4
def node178 : Tree := .node 19 node176 node177
def node179 : Tree := .node 31 node174 node178
def node180 : Tree := .node 109 node172 node179
def node181 : Tree := .node 292 node169 node180
def node182 : Tree := .node 398 node154 node181
def node183 : Tree := .node 1801 node167 node182
def node184 : Tree := .node 4172 node142 node183
def node185 : Tree := .node 4173 node55 node184
def node186 : Tree := .node 70 node94 node57
def node187 : Tree := .node 36 node11 node81
def node188 : Tree := .node 106 node186 node187
def node189 : Tree := .node 4279 node185 node188
def node190 : Tree := .node 4280 node189 node22
def node191 : Tree := .node 4281 node55 node190
def node192 : Tree := .node 10 node57 node73
def node193 : Tree := .node 4291 node191 node192
def node194 : Tree := .node 4314 node54 node193
def node195 : Tree := .node 4316 node194 node39
def node196 : Tree := .node 4341 node34 node195
def sourceTree : Tree := node196
end M209.Source.TreeSource
end

section
/-! unit: M209.SourceData (from ProofSources/M209/SourceData.lean) -/

section

namespace M209.Source

/-- Resolve an instruction directly in the shared primitive tree. -/
def program (i : Nat) : Option Instruction :=
  if i < 4341 then TreeSource.resolve TreeSource.sourceTree i else none

/-- The corresponding route from the root to the source site. -/
def paths (i : Nat) : List Bool :=
  if i < 4341 then TreeSource.treePath TreeSource.sourceTree i else []

end M209.Source
end

section
/-! unit: ModelNativeProgramGraph (from ProofSources/ModelNativeProgramGraph.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- A fixed literal source site. The table is used without expanding it in proofs. -/
def siteGraph (k:Nat) (code:Option Instruction) : ArithmeticSemisentence 20 :=
 match code with
 | none => ⊥
 | some i => ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral k)]):ArithmeticSemisentence 20) ⋏ instructionGraph i
def tableGraph (p:Nat→Option Instruction) (sites:List Nat) : ArithmeticSemisentence 20 :=
 sites.foldr (fun k rest=>siteGraph k (p k) ⋎ rest) ⊥
def nativeProgramGraph : ArithmeticSemisentence 20 := tableGraph program (List.range 4341)
def programStep (s t:State M) : Prop := ∃k:Nat, k<4341 ∧ s.pc=(k:M) ∧ ∃i, program k=some i ∧ execute i s=some t
lemma siteGraph_eval (k:Nat) (code:Option Instruction) (v:Fin 20→M) :
 (siteGraph k code).Evalb v ↔ v 1=(k:M) ∧ ∃i,code=some i ∧
 execute i ⟨v 1,fun j=>v (oldIndex j)⟩=some ⟨v 0,fun j=>v (newIndex j)⟩ := by
 cases code <;> simp [siteGraph,instructionGraph_eval,numeral_eq_natCast]
lemma tableGraph_eval (p:Nat→Option Instruction) (sites:List Nat) (v:Fin 20→M) :
 (tableGraph p sites).Evalb v ↔ ∃k∈sites,v 1=(k:M) ∧ ∃i,p k=some i ∧
 execute i ⟨v 1,fun j=>v (oldIndex j)⟩=some ⟨v 0,fun j=>v (newIndex j)⟩ := by
 induction sites with
 | nil => simp [tableGraph]
 | cons a xs ih =>
   change ((siteGraph a (p a)).Evalb v ∨ (tableGraph p xs).Evalb v) ↔ _
   rw [siteGraph_eval,ih]
   simp
lemma nativeProgramGraph_eval (v:Fin 20→M) :
 nativeProgramGraph.Evalb v ↔ programStep ⟨v 1,fun j=>v (oldIndex j)⟩ ⟨v 0,fun j=>v (newIndex j)⟩ := by
 change (tableGraph program (List.range 4341)).Evalb v ↔ _
 rw [tableGraph_eval]
 simp only [List.mem_range,programStep]
end ZF209.NativeSource
end

section
/-! unit: ModelNativeHistory (from ProofSources/ModelNativeHistory.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def stateCode (s:State M) : M := modelCantor s.pc (modelCantor (s.registers 0) (modelCantor (s.registers 1) (modelCantor (s.registers 2) (modelCantor (s.registers 3) (modelCantor (s.registers 4) (modelCantor (s.registers 5) (modelCantor (s.registers 6) (modelCantor (s.registers 7) (s.registers 8)))))))))
def stateGraph : ArithmeticSemisentence 11 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 17) :> ((FFL.FirstOrder.Semiterm.bvar 18) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 16) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 15) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 14) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 13) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 11) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))))))
lemma stateGraph_eval (code pc r0 r1 r2 r3 r4 r5 r6 r7 r8:M) : stateGraph.Evalb ![code,pc,r0,r1,r2,r3,r4,r5,r6,r7,r8] ↔ code=stateCode ⟨pc,![r0,r1,r2,r3,r4,r5,r6,r7,r8]⟩ := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b := graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 simp [stateGraph,stateCode,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,hc]
def codedStep (a b:M) : Prop := ∃s t:State M, a=stateCode s ∧ b=stateCode t ∧ programStep s t
noncomputable def nativeStepFormula : ArithmeticSemiformula Nat 2 :=
 (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 20) :> ((FFL.FirstOrder.Semiterm.bvar 18) :> ((FFL.FirstOrder.Semiterm.bvar 17) :> ((FFL.FirstOrder.Semiterm.bvar 16) :> ((FFL.FirstOrder.Semiterm.bvar 15) :> ((FFL.FirstOrder.Semiterm.bvar 14) :> ((FFL.FirstOrder.Semiterm.bvar 13) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> ((FFL.FirstOrder.Semiterm.bvar 11) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> (![]))))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 21) :> ((FFL.FirstOrder.Semiterm.bvar 19) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))) (nativeProgramGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 19) :> ((FFL.FirstOrder.Semiterm.bvar 18) :> ((FFL.FirstOrder.Semiterm.bvar 17) :> ((FFL.FirstOrder.Semiterm.bvar 16) :> ((FFL.FirstOrder.Semiterm.bvar 15) :> ((FFL.FirstOrder.Semiterm.bvar 14) :> ((FFL.FirstOrder.Semiterm.bvar 13) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> ((FFL.FirstOrder.Semiterm.bvar 11) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))))))))))))))))))))))))))))
lemma nativeGraph_vector (op ip a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8:M) : nativeProgramGraph.Evalb ![op,ip,a0,a1,a2,a3,a4,a5,a6,a7,a8,b0,b1,b2,b3,b4,b5,b6,b7,b8] ↔ programStep ⟨ip,![a0,a1,a2,a3,a4,a5,a6,a7,a8]⟩ ⟨op,![b0,b1,b2,b3,b4,b5,b6,b7,b8]⟩ := by
 rw [nativeProgramGraph_eval]
 have ho : (fun j=>![op,ip,a0,a1,a2,a3,a4,a5,a6,a7,a8,b0,b1,b2,b3,b4,b5,b6,b7,b8] (oldIndex j))=![a0,a1,a2,a3,a4,a5,a6,a7,a8] := by funext j; rcases j with ⟨j,hj⟩; have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := (by omega); rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> rfl
 have hn : (fun j=>![op,ip,a0,a1,a2,a3,a4,a5,a6,a7,a8,b0,b1,b2,b3,b4,b5,b6,b7,b8] (newIndex j))=![b0,b1,b2,b3,b4,b5,b6,b7,b8] := by funext j; rcases j with ⟨j,hj⟩; have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := (by omega); rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> rfl
 simp only [ho,hn,Matrix.cons_val_zero,Matrix.cons_val_one]
lemma nativeStepFormula_eval (ρ:Nat→M) (a b:M) : nativeStepFormula.Eval ![a,b] ρ ↔ codedStep a b := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [hv,nativeStepFormula,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq,Empty.eq_elim,stateGraph_eval,nativeGraph_vector]
 constructor
 · rintro ⟨op,ip,a0,a1,a2,a3,a4,a5,a6,a7,a8,ha,b0,b1,b2,b3,b4,b5,b6,b7,b8,hb,hr⟩
   exact ⟨⟨ip,![a0,a1,a2,a3,a4,a5,a6,a7,a8]⟩,⟨op,![b0,b1,b2,b3,b4,b5,b6,b7,b8]⟩,ha,hb,hr⟩
 · rintro ⟨s,t,ha,hb,hr⟩
   have hs:s.registers=![s.registers 0,s.registers 1,s.registers 2,s.registers 3,s.registers 4,s.registers 5,s.registers 6,s.registers 7,s.registers 8] := by funext j; rcases j with ⟨j,hj⟩; have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := (by omega); rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> rfl
   have ht:t.registers=![t.registers 0,t.registers 1,t.registers 2,t.registers 3,t.registers 4,t.registers 5,t.registers 6,t.registers 7,t.registers 8] := by funext j; rcases j with ⟨j,hj⟩; have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := (by omega); rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> rfl
   refine ⟨t.pc,s.pc,s.registers 0,s.registers 1,s.registers 2,s.registers 3,s.registers 4,s.registers 5,s.registers 6,s.registers 7,s.registers 8,?_,t.registers 0,t.registers 1,t.registers 2,t.registers 3,t.registers 4,t.registers 5,t.registers 6,t.registers 7,t.registers 8,?_,?_⟩
   · simpa only [←hs] using ha
   · simpa only [←ht] using hb
   · simpa only [←hs,←ht] using hr
end ZF209.NativeSource
end

section
/-! unit: ModelNativeRun (from ProofSources/ModelNativeRun.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def nativeRunEdge (initial next tail:M) : Prop :=
 (tail=0 ∧ next=initial) ∨ (tail≠0 ∧ codedStep (modelListHead tail) next)
def nativeRunHistory (initial code:M) : Prop := code≠0 ∧ modelTrace (nativeRunEdge initial) code
noncomputable def nativeRunFormula : ArithmeticSemiformula Nat 2 :=
 (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (Semiformula.ballLT (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 4)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (nativeStepFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))))))))))))))))
lemma nativeRunFormula_eval (ρ:Nat→M) (initial code:M) :
 nativeRunFormula.Eval ![initial,code] ρ ↔ nativeRunHistory initial code := by
 have hv (z:M) : (fun _ : Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [nativeRunFormula,nativeRunHistory,nativeRunEdge,modelTrace,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,tailIterationGraph_defined.iff,
 ruleHead_defined.iff,ruleTail_defined.iff,nativeStepFormula_eval,eq_comm]
lemma nativeRunHistory_singleton (initial:M) : nativeRunHistory initial (modelListCons initial 0) := by
 constructor
 · unfold modelListCons; simp
 · rw [modelTrace_cons]; exact ⟨modelTrace_zero _,Or.inl ⟨rfl,rfl⟩⟩
lemma nativeRunHistory_extend {initial code next:M} (h:nativeRunHistory initial code)
 (hs:codedStep (modelListHead code) next) : nativeRunHistory initial (modelListCons next code) := by
 constructor
 · unfold modelListCons; simp
 · rw [modelTrace_cons]; exact ⟨h.2,Or.inr ⟨h.1,hs⟩⟩
end ZF209.NativeSource
end

section
/-! unit: ModelResidualTransferLoop (from ProofSources/ModelResidualTransferLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ResidualSource
open ZF209.NativeSource ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def transferState (ρ:Nat→M) (pc y x:M) : NativeSource.State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4,y,ρ 6,ρ 7,x]⟩
def transferTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (transferState ρ 38 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (transferState ρ 41 0 (x+y))
noncomputable def transferFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 38) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 41) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> (![]))))))))))))))))))))))
lemma transferFormula_eval (ρ:Nat→M) (y:M) : transferFormula.Eval ![y] ρ ↔ transferTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [transferFormula,transferTerminates,transferState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def transfer_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>transferTerminates ρ (v 0)) := by
 refine ⟨transferFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (transferFormula_eval ρ (v 0)).symm
private lemma extend_from {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero (ρ:Nat→M) (x:M) : programStep (transferState ρ 38 0 x) (transferState ρ 41 0 x) := by
 refine ⟨38,by decide,by simp [transferState],.dec 5 41 39,by decide,?_⟩
 simp [NativeSource.execute,transferState,registerIndex]
private lemma step_dec (ρ:Nat→M) (y x:M) : programStep (transferState ρ 38 (y+1) x) (transferState ρ 39 y x) := by
 refine ⟨38,by decide,by simp [transferState],.dec 5 41 39,by decide,?_⟩
 unfold NativeSource.execute
 dsimp only
 rw [if_neg (show (transferState ρ 38 (y+1) x).registers (registerIndex 5)≠0 from by change y+1≠0; simp)]
 change some ⟨(39:M),fun j=>if j.val=5 then modelPredecessor ((transferState ρ 38 (y+1) x).registers j) else (transferState ρ 38 (y+1) x).registers j⟩=some (transferState ρ 39 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [transferState,modelPredecessor_succ]
private lemma step_inc (ρ:Nat→M) (y x:M) : programStep (transferState ρ 39 y x) (transferState ρ 40 y (x+1)) := by
 refine ⟨39,by decide,by simp [transferState],.inc 8 40,by decide,?_⟩
 simp only [NativeSource.execute,transferState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump (ρ:Nat→M) (y x:M) : programStep (transferState ρ 40 y x) (transferState ρ 38 y x) := by
 refine ⟨40,by decide,by simp [transferState],.jump 38,by decide,?_⟩
 simp [NativeSource.execute,transferState]
theorem transfer_terminates (ρ:Nat→M) : ∀y:M,transferTerminates ρ y := by
 apply (transfer_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (transferState ρ 41 0 x)) hist,extend_from _ _ hr hh (step_zero ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from _ _ hr hh (step_dec ρ y x)
   have h2:=extend_from _ _ h1 (modelListHead_cons _ _) (step_inc ρ y x)
   have h3:=extend_from _ _ h2 (modelListHead_cons _ _) (step_jump ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.ResidualSource
end

section
/-! unit: ModelNativeTransferLoop (from ProofSources/ModelNativeTransferLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def transferState (ρ:Nat→M) (pc y x:M) : State M :=
 ⟨pc,![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4,y,ρ 6,ρ 7,x]⟩
def transferTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (transferState ρ 15 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (transferState ρ 18 0 (x+y))
noncomputable def transferFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 15) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 18) :> ((Semiterm.fvar 0) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> (![]))))))))))))))))))))))
lemma transferFormula_eval (ρ:Nat→M) (y:M) : transferFormula.Eval ![y] ρ ↔ transferTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [transferFormula,transferTerminates,transferState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def transfer_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>transferTerminates ρ (v 0)) := by
 refine ⟨transferFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (transferFormula_eval ρ (v 0)).symm
private lemma extend_from_t {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero_t (ρ:Nat→M) (x:M) : programStep (transferState ρ 15 0 x) (transferState ρ 18 0 x) := by
 refine ⟨15,by decide,by simp [transferState],.dec 5 18 16,by decide,?_⟩
 simp [execute,transferState,registerIndex]
private lemma step_dec_t (ρ:Nat→M) (y x:M) : programStep (transferState ρ 15 (y+1) x) (transferState ρ 16 y x) := by
 refine ⟨15,by decide,by simp [transferState],.dec 5 18 16,by decide,?_⟩
 unfold execute
 dsimp only
 rw [if_neg (show (transferState ρ 15 (y+1) x).registers (registerIndex 5)≠0 from by change y+1≠0; simp)]
 change some ⟨(16:M),fun j=>if j.val=5 then modelPredecessor ((transferState ρ 15 (y+1) x).registers j) else (transferState ρ 15 (y+1) x).registers j⟩=some (transferState ρ 16 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [transferState,modelPredecessor_succ]
private lemma step_inc_t (ρ:Nat→M) (y x:M) : programStep (transferState ρ 16 y x) (transferState ρ 17 y (x+1)) := by
 refine ⟨16,by decide,by simp [transferState],.inc 8 17,by decide,?_⟩
 simp only [execute,transferState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump_t (ρ:Nat→M) (y x:M) : programStep (transferState ρ 17 y x) (transferState ρ 15 y x) := by
 refine ⟨17,by decide,by simp [transferState],.jump 15,by decide,?_⟩
 simp [execute,transferState]
theorem transfer_terminates (ρ:Nat→M) : ∀y:M,transferTerminates ρ y := by
 apply (transfer_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (transferState ρ 18 0 x)) hist,extend_from_t _ _ hr hh (step_zero_t ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from_t _ _ hr hh (step_dec_t ρ y x)
   have h2:=extend_from_t _ _ h1 (modelListHead_cons _ _) (step_inc_t ρ y x)
   have h3:=extend_from_t _ _ h2 (modelListHead_cons _ _) (step_jump_t ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.NativeSource
end

section
/-! unit: ModelNativeRestoreYLoop (from ProofSources/ModelNativeRestoreYLoop.lean) -/
section
set_option maxRecDepth 2000
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.NativeSource
open ZFR.ArithmeticRepresentation ZF209.MM0ModelPeano M209.Source
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def restoreYState (ρ:Nat→M) (pc y x:M) : State M :=
 ⟨pc,![x,ρ 1,ρ 2,ρ 3,ρ 4,y,ρ 6,ρ 7,ρ 8]⟩
def restoreYTerminates (ρ:Nat→M) (y:M) : Prop := ∀x initial hist:M,
 nativeRunHistory initial hist → modelListHead hist=stateCode (restoreYState ρ 19 y x) →
 ∃out:M,nativeRunHistory initial out ∧ modelListHead out=stateCode (restoreYState ρ 22 0 (x+y))
noncomputable def restoreYFormula : ArithmeticSemiformula Nat 1 :=
 (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 19) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.fvar 8) :> (![]))))))))))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nativeRunFormula ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (stateGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 22) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 6)]) :> ((Semiterm.fvar 1) :> ((Semiterm.fvar 2) :> ((Semiterm.fvar 3) :> ((Semiterm.fvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((Semiterm.fvar 6) :> ((Semiterm.fvar 7) :> ((Semiterm.fvar 8) :> (![]))))))))))))))))))))))
lemma restoreYFormula_eval (ρ:Nat→M) (y:M) : restoreYFormula.Eval ![y] ρ ↔ restoreYTerminates ρ y := by
 have hv (z:M) : (fun _:Fin 1=>z)=![z] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 simp [restoreYFormula,restoreYTerminates,restoreYState,Semiformula.eval_rew,Function.comp_def,
 Matrix.comp_vecCons',Matrix.empty_eq,hv,Empty.eq_elim,nativeRunFormula_eval,ruleHead_defined.iff,stateGraph_eval,numeral_eq_natCast]
noncomputable def restoreY_certificate (ρ:Nat→M) : FormulaCertificate ρ 1 (fun v=>restoreYTerminates ρ (v 0)) := by
 refine ⟨restoreYFormula,?_⟩
 intro v
 have hv:v=![v 0] := by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
 rw [hv]; exact (restoreYFormula_eval ρ (v 0)).symm
private lemma extend_from_r {initial hist:M} (s t:State M) (hr:nativeRunHistory initial hist)
 (hh:modelListHead hist=stateCode s) (hs:programStep s t) :
 nativeRunHistory initial (modelListCons (stateCode t) hist) := by
 apply nativeRunHistory_extend hr
 rw [hh]; exact ⟨s,t,rfl,rfl,hs⟩
private lemma step_zero_r (ρ:Nat→M) (x:M) : programStep (restoreYState ρ 19 0 x) (restoreYState ρ 22 0 x) := by
 refine ⟨19,by decide,by simp [restoreYState],.dec 5 22 20,by decide,?_⟩
 simp [execute,restoreYState,registerIndex]
private lemma step_dec_r (ρ:Nat→M) (y x:M) : programStep (restoreYState ρ 19 (y+1) x) (restoreYState ρ 20 y x) := by
 refine ⟨19,by decide,by simp [restoreYState],.dec 5 22 20,by decide,?_⟩
 unfold execute
 dsimp only
 rw [if_neg (show (restoreYState ρ 19 (y+1) x).registers (registerIndex 5)≠0 from by change y+1≠0; simp)]
 change some ⟨(20:M),fun j=>if j.val=5 then modelPredecessor ((restoreYState ρ 19 (y+1) x).registers j) else (restoreYState ρ 19 (y+1) x).registers j⟩=some (restoreYState ρ 20 y x)
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp [restoreYState,modelPredecessor_succ]
private lemma step_inc_r (ρ:Nat→M) (y x:M) : programStep (restoreYState ρ 20 y x) (restoreYState ρ 21 y (x+1)) := by
 refine ⟨20,by decide,by simp [restoreYState],.inc 0 21,by decide,?_⟩
 simp only [execute,restoreYState]
 congr 2
 funext j
 rcases j with ⟨j,hj⟩
 have hh : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
 rcases hh with h0|h1|h2|h3|h4|h5|h6|h7|h8 <;> subst j <;> simp
private lemma step_jump_r (ρ:Nat→M) (y x:M) : programStep (restoreYState ρ 21 y x) (restoreYState ρ 19 y x) := by
 refine ⟨21,by decide,by simp [restoreYState],.jump 19,by decide,?_⟩
 simp [execute,restoreYState]
theorem restoreY_terminates (ρ:Nat→M) : ∀y:M,restoreYTerminates ρ y := by
 apply (restoreY_certificate ρ).induction
 · intro x initial hist hr hh
   refine ⟨modelListCons (stateCode (restoreYState ρ 22 0 x)) hist,extend_from_r _ _ hr hh (step_zero_r ρ x),?_⟩
   simp [modelListHead_cons]
 · intro y ih x initial hist hr hh
   have h1:=extend_from_r _ _ hr hh (step_dec_r ρ y x)
   have h2:=extend_from_r _ _ h1 (modelListHead_cons _ _) (step_inc_r ρ y x)
   have h3:=extend_from_r _ _ h2 (modelListHead_cons _ _) (step_jump_r ρ y (x+1))
   obtain ⟨out,ho,he⟩:=ih (x+1) initial _ h3 (modelListHead_cons _ _)
   refine ⟨out,ho,?_⟩
   simpa [add_assoc,add_comm,add_left_comm] using he
end ZF209.NativeSource
end


