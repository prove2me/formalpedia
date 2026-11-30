-- Prove2me | Definitions.hex_66.hex_48.Def_ADDN_A01_010
-- name    : ADDN_A01_010
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:14.927955+00:00
-- url     : https://prove2.me/theorems/6648cd23-e807-541b-99e6-5b2ce0e327cd
-- title:
--   ADDN library part A01_010
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackGaussianNormalHeaders`, `Counting.StackPositiveNaturalsCall`, `Counting.EncodingGaussianOperation`, `Counting.StackEmitIndex`, `Counting.StackGaussianTranscriptWords`, `Counting.StackGaussianTranscript`, `Counting.StoredGaussianIteration`, `Counting.StoredGaussianPivots`, `Counting.StoredGaussianDirectSolve`, `Counting.StackRealizabilityAccumulate`, `Counting.StackRealizabilityCountItem`, `Counting.StackRealizabilityCountsLoop`, `Counting.StackRealizabilityCountsPrefix`, `Counting.StackAuditSum`, `Counting.StackAuditSumSpec`, `Counting.StackAuditPropagationAssign`, `Counting.StackAuditPropagationAssignCurrent`, `Counting.StackAuditPropagationAvailable`, `Counting.StackAuditPropagationAnchorItem`, `Counting.AuditPropagationOrder`, `Counting.EncodingArrayUpdateBounds`, `Counting.AuditPropagationAnchorBounds`, `Counting.StackAuditPropagationIndex`, `Counting.StackRealizabilityPreservingSum`, `Counting.StackRealizabilitySelectedSum`, `Counting.StackRealizabilityChildHeader`, `Counting.StackRealizabilityChildFields`, `Counting.StackRealizabilityPreservingPass`, `Counting.StackRealizabilityWeightedAccumulate`, `Counting.StackRealizabilitySelectedProduct`, `Counting.StackRealizabilityWeightLookup`, `Counting.StackAuditDescendantQuery`, `Counting.StackSubtractLength`, `Counting.StackNetworkComplementFile`, `Counting.StackRoutineReadBit`, `Counting.StackDagKeyLeader` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.GaussianNormal
open Routine
set_option backward.isDefEq.respectTransparency false
def matrixHeaderRoles : PowerWorkspace 48 := ⟨![44,50,2,3,52],by decide⟩
def rowHeaderRoles : PowerWorkspace 48 := ⟨![44,49,2,3,52],by decide⟩
abbrev emitHeaders : Routine 51 := sequence (emitNatural 48 matrixHeaderRoles)
  (sequence (pushBit 44 true) (sequence (emitNatural 48 rowHeaderRoles) (discardBit 44)))
theorem emitHeaders_executes (store : Fin 53 → List Bool)
    (counter : store 2=[]) (binary : store 3=[]) (scratch : store 52=[])
    (rowEmpty : store 49=[]) (matrixEmpty : store 50=[]) :
    ∃ time ≤ 50*((store 44).length+2)^2,
      Executes emitHeaders store time
        (Function.update (Function.update store 50 (Encoding.natural.encode (store 44).length))
          49 (Encoding.natural.encode ((store 44).length+1))) := by
  let matrix := Function.update store 50 (Encoding.natural.encode (store 44).length)
  let incremented := Function.update matrix 44 (true::store 44)
  let row := Function.update incremented 49 (Encoding.natural.encode ((store 44).length+1))
  obtain ⟨firstTime,firstBound,a⟩ := emitNatural_executes 48 matrixHeaderRoles store counter binary scratch
  have firstStore : Function.update store (matrixHeaderRoles 1)
      (Encoding.natural.encode (store (matrixHeaderRoles 0)).length++store (matrixHeaderRoles 1))=matrix := by
    simp [matrixHeaderRoles,matrix,matrixEmpty]
  rw [firstStore] at a
  have b := pushBit_executes (44 : Fin 53) true matrix
  have next : Function.update matrix 44 (true::matrix 44)=incremented := by simp [matrix,incremented]
  rw [next] at b
  obtain ⟨secondTime,secondBound,c⟩ := emitNatural_executes 48 rowHeaderRoles incremented
    (by simp [incremented,matrix,rowHeaderRoles,counter])
    (by simp [incremented,matrix,rowHeaderRoles,binary])
    (by simp [incremented,matrix,rowHeaderRoles,scratch])
  have secondStore : Function.update incremented (rowHeaderRoles 1)
      (Encoding.natural.encode (incremented (rowHeaderRoles 0)).length++incremented (rowHeaderRoles 1))=row := by
    simp [rowHeaderRoles,incremented,matrix,row,rowEmpty]
  rw [secondStore] at c
  have d := discardBit_executes (44 : Fin 53) row
  have restored : Function.update row 44 (row 44).tail=
      Function.update matrix 49 (Encoding.natural.encode ((store 44).length+1)) := by
    funext r;fin_cases r <;> simp [row,incremented,matrix]
  rw [restored] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  change firstTime ≤ 20*((store 44).length+1)^2 at firstBound
  change secondTime ≤ 20*((true::store 44).length+1)^2 at secondBound
  simp only [List.length_cons] at secondBound
  have mono := Nat.pow_le_pow_left (show (store 44).length+1≤(store 44).length+2 by omega) 2
  have same : ((store 44).length+1+1)^2=((store 44).length+2)^2 := by congr 1
  rw [same] at secondBound
  have positive : 1≤((store 44).length+2)^2 := Nat.one_le_pow 2 _ (by omega)
  omega
end Counting.StackMachine.GaussianNormal
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.PositiveNaturalsCall
open Routine
def file (input output privateInput privateOutput : List Bool) : Fin 20 → List Bool :=
  ![input,output,[],[],privateInput,privateOutput,[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def addresses : Fin 16 ↪ Fin 20 := ⟨fun r => ⟨r.val+4,by omega⟩,
  by intro a b equal; apply Fin.ext; have := congrArg (fun r : Fin 20 => r.val) equal; dsimp at this; omega⟩
abbrev invoke (scalar : Routine 14) : Routine 18 :=
  sequence (ofProgram (ListPrograms.copyProgram 17 0 4 2))
    (sequence (relocate (isolate scalar) addresses) (move 17 5 1 2))
theorem invoke_executes (scalar : Routine 14) (function : List Bool → List Bool)
    (bound : Nat → Nat) (computes : ComputesIn scalar.program function bound) (input : List Bool) :
    ∃ time ≤ 30*(bound input.length+input.length+3),
      Executes (invoke scalar) (file input [] [] []) time (file input (function input) [] []) := by
  have copied := copy_executes 17 0 4 2 (by decide) (by decide) (by decide) (file input [] [] []) rfl
  have copiedStore : Function.update (file input [] [] []) 4 (input++[]) = file input [] input [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*input.length+2) (Function.update (file input [] [] []) 4 (input++[])) at copied
  rw [copiedStore] at copied
  obtain ⟨time,bounded,ran⟩ := isolate_executes scalar function bound computes input
  have called : Executes (relocate (isolate scalar) addresses) (file input [] input []) time (file input [] [] (function input)) := by
    apply relocate_executes_frame (isolate scalar) addresses _ _ _ _ time _ _ _ ran
    · funext r; fin_cases r <;> simp [file,addresses,inputStore]
    · intro r; fin_cases r <;> simp [file,addresses,outputStore]
    · intro r outside
      fin_cases r
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · exact False.elim (outside 0 rfl)
      · exact False.elim (outside 1 rfl)
      all_goals simp [file]
  have moved := move_executes 17 5 1 2 (by decide) (by decide) (by decide) (file input [] [] (function input)) rfl
  have movedStore : Function.update (Function.update (file input [] [] (function input)) 1 (function input++[])) 5 [] =
      file input (function input) [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*(function input).length+4)
    (Function.update (Function.update (file input [] [] (function input)) 1 (function input++[])) 5 []) at moved
  rw [movedStore] at moved
  refine ⟨_,?_,copied.sequence (called.sequence moved)⟩
  have length := computed_length_le scalar function bound computes input
  change time ≤ 17*(bound input.length+input.length+3) at bounded
  omega
abbrev test := invoke RationalArithmetic.Predicates.positiveIntegralRoutine
abbrev extract := invoke RationalArithmetic.numeratorToNatRoutine
theorem test_executes (input : List Bool) :
    ∃ time ≤ 2000*(input.length+1),
      Executes test (file input [] [] []) time
        (file input [RationalArithmetic.Predicates.positiveIntegralPredicate input] [] []) := by
  obtain ⟨time,bounded,ran⟩ := invoke_executes RationalArithmetic.Predicates.positiveIntegralRoutine
    _ _ RationalArithmetic.Predicates.positiveIntegral_computes input
  refine ⟨time,bounded.trans ?_,ran⟩
  simp only [Complexity.polynomial,pow_one]
  omega
theorem extract_executes (input : List Bool) :
    ∃ time ≤ 2000*(input.length+1),
      Executes extract (file input [] [] []) time
        (file input (Encoding.natural.encode (RationalArithmetic.numeratorNatural input)) [] []) := by
  obtain ⟨time,bounded,ran⟩ := invoke_executes RationalArithmetic.numeratorToNatRoutine
    _ _ RationalArithmetic.numeratorToNat_computes input
  refine ⟨time,bounded.trans ?_,ran⟩
  simp only [Complexity.polynomial,pow_one]
  omega
end Counting.StackMachine.PositiveNaturalsCall
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
inductive RawRowOp where
  | swap (first second : Nat)
  | scale (row : Nat) (factor : Rat)
  | add (target source : Nat) (factor : Rat)
deriving DecidableEq, Repr
namespace RawRowOp
def ofRowOp {q : Nat} : RowOp q → RawRowOp
  | .swap first second => .swap first.val second.val
  | .scale row factor => .scale row.val factor
  | .add target source factor => .add target.val source.val factor
def toRowOp? (q : Nat) : RawRowOp → Option (RowOp q)
  | .swap first second =>
      if hFirst : first<q then
        if hSecond : second<q then some (.swap ⟨first,hFirst⟩ ⟨second,hSecond⟩) else none
      else none
  | .scale row factor =>
      if hRow : row<q then some (.scale ⟨row,hRow⟩ factor) else none
  | .add target source factor =>
      if hTarget : target<q then
        if hSource : source<q then some (.add ⟨target,hTarget⟩ ⟨source,hSource⟩ factor) else none
      else none
@[simp] theorem toRowOp_ofRowOp {q : Nat} (operation : RowOp q) :
    toRowOp? q (ofRowOp operation)=some operation := by
  cases operation <;> simp [ofRowOp,toRowOp?]
theorem ofRowOp_injective (q : Nat) : Function.Injective (@ofRowOp q) := by
  intro first second same
  have interpreted := congrArg (toRowOp? q) same
  simpa only [toRowOp_ofRowOp,Option.some.injEq] using interpreted
abbrev Fields := Nat×Nat×Nat×Rat
def fields : RawRowOp → Fields
  | .swap first second => (0,first,second,0)
  | .scale row factor => (1,row,0,factor)
  | .add target source factor => (2,target,source,factor)
def fromFields (value : Fields) : RawRowOp :=
  if value.1=0 then .swap value.2.1 value.2.2.1
  else if value.1=1 then .scale value.2.1 value.2.2.2
  else .add value.2.1 value.2.2.1 value.2.2.2
@[simp] theorem fromFields_fields (operation : RawRowOp) : fromFields operation.fields=operation := by
  cases operation <;> simp [fields,fromFields]
end RawRowOp
namespace Encoding
def rawRowOpFields : Codec RawRowOp.Fields :=
  product natural (product natural (product natural rational))
def rawRowOp : Codec RawRowOp :=
  transport rawRowOpFields RawRowOp.fields RawRowOp.fromFields RawRowOp.fromFields_fields
@[simp] theorem rawRowOp_swap (first second : Nat) :
    rawRowOp.encode (.swap first second)=
      natural.encode 0++natural.encode first++natural.encode second++rational.encode 0 := by
  simp only [rawRowOp,transport,rawRowOpFields,product,RawRowOp.fields,List.append_assoc]
@[simp] theorem rawRowOp_scale (row : Nat) (factor : Rat) :
    rawRowOp.encode (.scale row factor)=
      natural.encode 1++natural.encode row++natural.encode 0++rational.encode factor := by
  simp only [rawRowOp,transport,rawRowOpFields,product,RawRowOp.fields,List.append_assoc]
@[simp] theorem rawRowOp_add (target source : Nat) (factor : Rat) :
    rawRowOp.encode (.add target source factor)=
      natural.encode 2++natural.encode target++natural.encode source++rational.encode factor := by
  simp only [rawRowOp,transport,rawRowOpFields,product,RawRowOp.fields,List.append_assoc]
theorem rawRowOp_roundtrip (operation : RawRowOp) (suffix : List Bool) :
    rawRowOp.decode (rawRowOp.encode operation++suffix)=some (operation,suffix) :=
  rawRowOp.roundtrip operation suffix
def gaussianOpsRev (operations : List RawRowOp) : List Bool :=
  sequence (framed rawRowOp) operations
@[simp] theorem gaussianOpsRev_cons (operation : RawRowOp) (operations : List RawRowOp) :
    gaussianOpsRev (operation::operations)=frame (rawRowOp.encode operation)++gaussianOpsRev operations := rfl
theorem gaussianOpsRev_parse (operations : List RawRowOp) (suffix : List Bool) :
    parseCount (framed rawRowOp) operations.length (gaussianOpsRev operations++suffix)=some (operations,suffix) :=
  parseCount_sequence (framed rawRowOp) operations suffix
theorem rawRowOp_length (operation : RawRowOp) :
    (rawRowOp.encode operation).length=
      2*operation.fields.1.size+1+(2*operation.fields.2.1.size+1)+
      (2*operation.fields.2.2.1.size+1)+(rational.encode operation.fields.2.2.2).length := by
  simp only [rawRowOp,transport,rawRowOpFields,product,List.length_append,natural_length]
  omega
end Encoding
end Counting
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def emitIndex (extra : Nat) (w : PowerWorkspace extra) : Routine (extra+3) :=
  sequence (discardBit (w 0))
    (sequence (emitNatural extra w) (pushBit (w 0) true))
theorem emitIndex_executes (extra : Nat) (w : PowerWorkspace extra)
    (store : Fin (extra+5) → List Bool) (index : Nat)
    (source : store (w 0)=List.replicate (index+1) true)
    (counterEmpty : store (w 2)=[]) (binaryEmpty : store (w 3)=[])
    (workEmpty : store (w 4)=[]) :
    ∃ transitions ≤ 24*(index+1)^2,
      Executes (emitIndex extra w) store transitions
        (Function.update store (w 1) (Encoding.natural.encode index++store (w 1))) := by
  let shortened := Function.update store (w 0) (List.replicate index true)
  have discard : Executes (discardBit (w 0)) store 1 shortened := by
    simpa only [source,List.replicate_succ,List.tail_cons,shortened]
      using discardBit_executes (w 0) store
  obtain ⟨time,bounded,emitted⟩ := emitNatural_executes extra w shortened
    (by simp [shortened,w.injective.eq_iff,counterEmpty])
    (by simp [shortened,w.injective.eq_iff,binaryEmpty])
    (by simp [shortened,w.injective.eq_iff,workEmpty])
  have shortenedLength : (shortened (w 0)).length=index := by simp [shortened]
  have shortenedOutput : shortened (w 1)=store (w 1) := by
    simp [shortened,w.injective.eq_iff]
  rw [shortenedLength,shortenedOutput] at emitted
  rw [shortenedLength] at bounded
  let output := Function.update shortened (w 1) (Encoding.natural.encode index++store (w 1))
  have restore := pushBit_executes (w 0) true output
  have restored : Function.update output (w 0) (true::output (w 0))=
      Function.update store (w 1) (Encoding.natural.encode index++store (w 1)) := by
    funext register
    by_cases first : register=w 0
    · subst register
      simp [output,shortened,w.injective.eq_iff,source,List.replicate_succ]
    · simp [output,shortened,Function.update,first]
  rw [restored] at restore
  refine ⟨1+1+(time+1+1),?_,discard.sequence (emitted.sequence restore)⟩
  have positive : 0 < (index+1)^2 := by positivity
  omega
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.GaussianTranscript
open Routine
set_option backward.isDefEq.respectTransparency false
inductive Kind where
  | swap | scale | add
deriving DecidableEq, Repr
def Kind.tag : Kind → Nat | .swap => 0 | .scale => 1 | .add => 2
def Kind.operation : Kind → Nat → Nat → Rat → RawRowOp
  | .swap,first,second,_ => .swap first second
  | .scale,first,_,factor => .scale first factor
  | .add,first,second,factor => .add first second factor
abbrev Workspace (extra : Nat) := Fin 9 ↪ Fin (extra+9)
def firstPositions : Fin 5 ↪ Fin 9 := ⟨![0,5,6,7,8],by decide⟩
def secondPositions : Fin 5 ↪ Fin 9 := ⟨![1,5,6,7,8],by decide⟩
def firstRoles (extra : Nat) (w : Workspace extra) : PowerWorkspace (extra+4) := firstPositions.trans w
def secondRoles (extra : Nat) (w : Workspace extra) : PowerWorkspace (extra+4) := secondPositions.trans w
@[simp] theorem firstRoles_apply (extra : Nat) (w : Workspace extra) (i : Fin 5) :
    firstRoles extra w i=w (![0,5,6,7,8] i) := rfl
@[simp] theorem secondRoles_apply (extra : Nat) (w : Workspace extra) (i : Fin 5) :
    secondRoles extra w i=w (![1,5,6,7,8] i) := rfl
def factorWord (kind : Kind) (factor : List Bool) : List Bool :=
  if kind=.swap then Encoding.rational.encode 0 else factor
def secondIndex (kind : Kind) (second : Nat) : Nat := if kind=.scale then 0 else second
def factorRoutine (kind : Kind) (extra : Nat) (w : Workspace extra) : Routine (extra+7) :=
  if kind=.swap then prepend (w 5) (Encoding.rational.encode 0)
  else ofProgram (ListPrograms.copyProgram (extra+6) (w 2) (w 5) (w 8))
theorem factor_executes (kind : Kind) (extra : Nat) (w : Workspace extra)
    (store : Fin (extra+9) → List Bool) (scratch : store (w 8)=[]) :
    ∃ time ≤ 5*(factorWord kind (store (w 2))).length+2,
      Executes (factorRoutine kind extra w) store time
        (Function.update store (w 5) (factorWord kind (store (w 2))++store (w 5))) := by
  by_cases swap : kind=.swap
  · refine ⟨2*(Encoding.rational.encode 0).length,by simp only [factorWord,if_pos swap];omega,?_⟩
    simpa only [factorRoutine,factorWord,if_pos swap] using
      prepend_executes (w 5) (Encoding.rational.encode 0) store
  · refine ⟨5*(store (w 2)).length+2,by simp [factorWord,swap],?_⟩
    simpa only [factorRoutine,factorWord,if_neg swap] using
      copy_executes (extra+6) (w 2) (w 5) (w 8)
        (fun same => (by decide : (2:Fin 9)≠5) (w.injective same))
        (fun same => (by decide : (2:Fin 9)≠8) (w.injective same))
        (fun same => (by decide : (5:Fin 9)≠8) (w.injective same)) store scratch
def secondRoutine (kind : Kind) (extra : Nat) (w : Workspace extra) : Routine (extra+7) :=
  if kind=.scale then prepend (w 5) (Encoding.natural.encode 0)
  else emitIndex (extra+4) (secondRoles extra w)
theorem second_executes (kind : Kind) (extra : Nat) (w : Workspace extra)
    (store : Fin (extra+9) → List Bool) (second : Nat)
    (source : kind≠.scale → store (w 1)=List.replicate (second+1) true)
    (e6 : store (w 6)=[]) (e7 : store (w 7)=[]) (e8 : store (w 8)=[]) :
    ∃ time ≤ 24*(second+1)^2,
      Executes (secondRoutine kind extra w) store time
        (Function.update store (w 5) (Encoding.natural.encode (secondIndex kind second)++store (w 5))) := by
  by_cases scale : kind=.scale
  · refine ⟨2,?_,?_⟩
    · have positive : 0 < (second+1)^2 := by positivity
      omega
    · simpa [secondRoutine,secondIndex,scale,Encoding.natural,Encoding.frame] using
        prepend_executes (w 5) (Encoding.natural.encode 0) store
  · obtain ⟨time,bounded,ran⟩ := emitIndex_executes (extra+4) (secondRoles extra w) store second
      (source scale) e6 e7 e8
    exact ⟨time,bounded,by simpa [secondRoutine,secondIndex,scale] using ran⟩
def payload (kind : Kind) (first second : Nat) (factor : List Bool) : List Bool :=
  Encoding.natural.encode kind.tag++Encoding.natural.encode first++
    Encoding.natural.encode (secondIndex kind second)++factorWord kind factor
def payloadRoutine (kind : Kind) (extra : Nat) (w : Workspace extra) : Routine (extra+7) :=
  sequence (factorRoutine kind extra w)
    (sequence (secondRoutine kind extra w)
      (sequence (emitIndex (extra+4) (firstRoles extra w))
        (prepend (w 5) (Encoding.natural.encode kind.tag))))
theorem payload_executes (kind : Kind) (extra : Nat) (w : Workspace extra)
    (store : Fin (extra+9) → List Bool) (first second : Nat)
    (firstSource : store (w 0)=List.replicate (first+1) true)
    (secondSource : kind≠.scale → store (w 1)=List.replicate (second+1) true)
    (e5 : store (w 5)=[]) (e6 : store (w 6)=[]) (e7 : store (w 7)=[]) (e8 : store (w 8)=[]) :
    ∃ time ≤ 100*(first+second+(factorWord kind (store (w 2))).length+10)^2,
      Executes (payloadRoutine kind extra w) store time
        (Function.update store (w 5) (payload kind first second (store (w 2)))) := by
  obtain ⟨factorTime,factorBound,factorRun⟩ := factor_executes kind extra w store e8
  let factored := Function.update store (w 5) (factorWord kind (store (w 2))++store (w 5))
  obtain ⟨secondTime,secondBound,secondRun⟩ := second_executes kind extra w factored second
    (by simpa [factored,w.injective.eq_iff] using secondSource)
    (by simp [factored,w.injective.eq_iff,e6]) (by simp [factored,w.injective.eq_iff,e7])
    (by simp [factored,w.injective.eq_iff,e8])
  let withSecond := Function.update factored (w 5)
    (Encoding.natural.encode (secondIndex kind second)++factored (w 5))
  obtain ⟨firstTime,firstBound,firstRun⟩ := emitIndex_executes (extra+4) (firstRoles extra w) withSecond first
    (by simpa [withSecond,factored,w.injective.eq_iff] using firstSource)
    (by simp [withSecond,factored,w.injective.eq_iff,e6])
    (by simp [withSecond,factored,w.injective.eq_iff,e7])
    (by simp [withSecond,factored,w.injective.eq_iff,e8])
  let withFirst := Function.update withSecond (w 5) (Encoding.natural.encode first++withSecond (w 5))
  have tagRun := prepend_executes (w 5) (Encoding.natural.encode kind.tag) withFirst
  have combined := factorRun.sequence (secondRun.sequence (firstRun.sequence tagRun))
  have finalStore : Function.update withFirst (w 5) (Encoding.natural.encode kind.tag++withFirst (w 5))=
      Function.update store (w 5) (payload kind first second (store (w 2))) := by
    simp [withFirst,withSecond,factored,payload,e5,List.append_assoc]
  rw [finalStore] at combined
  refine ⟨factorTime+1+(secondTime+1+(firstTime+1+2*(Encoding.natural.encode kind.tag).length)),?_,combined⟩
  have tagBound : (Encoding.natural.encode kind.tag).length ≤ 5 := by cases kind <;> decide
  let size := first+second+(factorWord kind (store (w 2))).length+10
  have firstSize : first+1 ≤ size := by dsimp [size];omega
  have secondSize : second+1 ≤ size := by dsimp [size];omega
  have factorSize : (factorWord kind (store (w 2))).length ≤ size := by dsimp [size];omega
  have large : 1 ≤ size := by dsimp [size];omega
  have firstSquare := Nat.pow_le_pow_left firstSize 2
  have secondSquare := Nat.pow_le_pow_left secondSize 2
  have squareLarge : size ≤ size^2 := by nlinarith only [large]
  change factorTime+1+(secondTime+1+(firstTime+1+2*(Encoding.natural.encode kind.tag).length)) ≤ 100*size^2
  nlinarith only [factorBound,secondBound,firstBound,tagBound,firstSquare,secondSquare,factorSize,squareLarge,large]
theorem payload_canonical (kind : Kind) (first second : Nat) (factor : Rat) :
    payload kind first second (Encoding.rational.encode factor)=
      Encoding.rawRowOp.encode (kind.operation first second factor) := by
  cases kind <;> simp [payload,Kind.operation,Kind.tag,secondIndex,factorWord,List.append_assoc]
end Counting.StackMachine.GaussianTranscript
end
section
namespace Counting.StackMachine.GaussianTranscript
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem payload_length_le (kind : Kind) (first second : Nat) (factor : List Bool) :
    (payload kind first second factor).length ≤ 2*first+2*second+(factorWord kind factor).length+7 := by
  have firstBits : first.size ≤ first := Nat.size_le.mpr Nat.lt_two_pow_self
  have secondBits : (secondIndex kind second).size ≤ secondIndex kind second :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have secondBound : secondIndex kind second ≤ second := by cases kind <;> simp [secondIndex]
  have tagBound : (Encoding.natural.encode kind.tag).length ≤ 5 := by cases kind <;> decide
  simp only [payload,List.length_append]
  simp only [Encoding.natural_length] at tagBound ⊢
  omega
def emit (kind : Kind) (extra : Nat) (w : Workspace extra) : Routine (extra+7) :=
  sequence (payloadRoutine kind extra w)
    (sequence (frameRoutine (extra+6) (w 5) (w 3) (w 8)) (pushBit (w 4) true))
def result (extra : Nat) (w : Workspace extra) (store : Fin (extra+9) → List Bool)
    (word : List Bool) : Fin (extra+9) → List Bool :=
  Function.update (Function.update store (w 3) (Encoding.frame word++store (w 3)))
    (w 4) (true::store (w 4))
theorem emit_payload_executes (kind : Kind) (extra : Nat) (w : Workspace extra)
    (store : Fin (extra+9) → List Bool) (first second : Nat)
    (firstSource : store (w 0)=List.replicate (first+1) true)
    (secondSource : kind≠.scale → store (w 1)=List.replicate (second+1) true)
    (e5 : store (w 5)=[]) (e6 : store (w 6)=[]) (e7 : store (w 7)=[]) (e8 : store (w 8)=[]) :
    ∃ time ≤ 200*(first+second+(factorWord kind (store (w 2))).length+10)^2,
      Executes (emit kind extra w) store time
        (result extra w store (payload kind first second (store (w 2)))) := by
  obtain ⟨payloadTime,payloadBound,payloadRun⟩ := payload_executes kind extra w store first second
    firstSource secondSource e5 e6 e7 e8
  let word := payload kind first second (store (w 2))
  let withPayload := Function.update store (w 5) word
  have ne (i j : Fin 9) (different : i≠j) : w i≠w j := fun same => different (w.injective same)
  have framing := frame_executes (extra+6) (w 5) (w 3) (w 8)
    (ne 5 3 (by decide)) (ne 5 8 (by decide)) (ne 3 8 (by decide)) withPayload
    (by simp [withPayload,w.injective.eq_iff,e8])
  let framed := Function.update store (w 3) (Encoding.frame word++store (w 3))
  have restored : frameResult (extra+6) (w 5) (w 3) (w 8) withPayload=framed := by
    funext register
    by_cases source : register=w 5
    · subst register;simp [frameResult,framed,w.injective.eq_iff,e5]
    · by_cases output : register=w 3
      · subst register;simp [frameResult,withPayload,framed,w.injective.eq_iff]
      · by_cases scratch : register=w 8
        · subst register;simp [frameResult,framed,w.injective.eq_iff,e8]
        · simp [frameResult,withPayload,framed,source,output,scratch]
  rw [restored] at framing
  have increment := pushBit_executes (w 4) true framed
  have count : framed (w 4)=store (w 4) := by simp [framed,w.injective.eq_iff]
  rw [count] at increment
  have combined := payloadRun.sequence (framing.sequence increment)
  have length : (withPayload (w 5)).length=word.length := by simp [withPayload]
  rw [length] at combined
  refine ⟨payloadTime+1+(5*word.length+4+1+1),?_,combined⟩
  let size := first+second+(factorWord kind (store (w 2))).length+10
  have lengthBound : word.length ≤ 2*size := by
    have bound := payload_length_le kind first second (store (w 2))
    dsimp [word,size]
    omega
  have squareLarge : size ≤ size^2 := by simpa only [pow_two] using Nat.le_mul_self size
  have positive : 1 ≤ size := by dsimp [size];omega
  change payloadTime ≤ 100*size^2 at payloadBound
  change payloadTime+1+(5*word.length+4+1+1) ≤ 200*size^2
  nlinarith only [payloadBound,lengthBound,squareLarge,positive]
theorem payload_canonical_of_factor (kind : Kind) (first second : Nat) (factor : Rat) (bits : List Bool)
    (canonical : kind≠.swap → bits=Encoding.rational.encode factor) :
    payload kind first second bits=Encoding.rawRowOp.encode (kind.operation first second factor) := by
  by_cases swap : kind=.swap
  · subst kind;simp [payload,Kind.operation,Kind.tag,secondIndex,factorWord,List.append_assoc]
  · rw [canonical swap]
    exact payload_canonical kind first second factor
theorem emit_operation_executes (kind : Kind) (extra : Nat) (w : Workspace extra)
    (store : Fin (extra+9) → List Bool) (first second : Nat) (factor : Rat)
    (firstSource : store (w 0)=List.replicate (first+1) true)
    (secondSource : kind≠.scale → store (w 1)=List.replicate (second+1) true)
    (factorSource : kind≠.swap → store (w 2)=Encoding.rational.encode factor)
    (e5 : store (w 5)=[]) (e6 : store (w 6)=[]) (e7 : store (w 7)=[]) (e8 : store (w 8)=[]) :
    ∃ time ≤ 200*(first+second+(factorWord kind (store (w 2))).length+10)^2,
      Executes (emit kind extra w) store time
        (result extra w store (Encoding.rawRowOp.encode (kind.operation first second factor))) := by
  obtain ⟨time,bounded,ran⟩ := emit_payload_executes kind extra w store first second
    firstSource secondSource e5 e6 e7 e8
  rw [payload_canonical_of_factor kind first second factor _ factorSource] at ran
  exact ⟨time,bounded,ran⟩
end Counting.StackMachine.GaussianTranscript
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
variable {q : Nat}
def eliminateAt (pivot : Fin q) (state : GaussianState q) (index : Nat) : GaussianState q :=
  if inside : index<q then eliminateOne pivot state ⟨index,inside⟩ else state
def eliminateCount (pivot : Fin q) : Nat → Nat → GaussianState q → GaussianState q
  | _,0,state => state
  | start,count+1,state => eliminateCount pivot (start+1) count (eliminateAt pivot state start)
@[simp] theorem eliminateAt_fin (pivot row : Fin q) (state : GaussianState q) :
    eliminateAt pivot state row.val=eliminateOne pivot state row := by simp [eliminateAt,row.isLt]
@[simp] theorem eliminateAt_ok (pivot : Fin q) (state : GaussianState q) (index : Nat) :
    (eliminateAt pivot state index).ok=state.ok := by
  unfold eliminateAt eliminateOne
  split_ifs <;> rfl
@[simp] theorem eliminateCount_ok (pivot : Fin q) (start count : Nat) (state : GaussianState q) :
    (eliminateCount pivot start count state).ok=state.ok := by
  induction count generalizing start state with
  | zero => rfl
  | succ count ih => simp [eliminateCount,ih]
theorem eliminateCount_range (pivot : Fin q) (start count : Nat) (state : GaussianState q) :
    eliminateCount pivot start count state=(List.range' start count).foldl (eliminateAt pivot) state := by
  induction count generalizing start state with
  | zero => rfl
  | succ count ih => simp only [eliminateCount,List.range'_succ,List.foldl_cons,ih]
private theorem map_finRange_val_it (q : Nat) : (List.finRange q).map Fin.val=List.range q := by
  apply List.ext_getElem (by simp)
  intro i leftBound rightBound
  simp
theorem eliminateCount_full (pivot : Fin q) (state : GaussianState q) :
    eliminateCount pivot 0 q state=eliminateRows pivot (List.finRange q) state := by
  rw [eliminateCount_range,←List.range_eq_range',←map_finRange_val_it,List.foldl_map]
  have equal : (fun (state : GaussianState q) (row : Fin q) => eliminateAt pivot state row.val)=
      eliminateOne pivot := by
    funext state row;exact eliminateAt_fin pivot row state
  rw [equal]
  rfl
theorem eliminateCount_add (pivot : Fin q) (start first second : Nat) (state : GaussianState q) :
    eliminateCount pivot start (first+second) state=
      eliminateCount pivot (start+first) second (eliminateCount pivot start first state) := by
  induction first generalizing start state with
  | zero => simp [eliminateCount]
  | succ first ih =>
    simp only [Nat.succ_add,eliminateCount,ih]
    congr 1
theorem eliminateAt_ops_length_le (pivot : Fin q) (state : GaussianState q) (index : Nat) :
    (eliminateAt pivot state index).opsRev.length ≤ state.opsRev.length+1 := by
  unfold eliminateAt eliminateOne
  split_ifs <;> simp [emit]
theorem eliminateCount_ops_length_le (pivot : Fin q) (start count : Nat) (state : GaussianState q) :
    (eliminateCount pivot start count state).opsRev.length ≤ state.opsRev.length+count := by
  induction count generalizing start state with
  | zero => simp [eliminateCount]
  | succ count ih =>
    have next := ih (start+1) (eliminateAt pivot state start)
    have length := eliminateAt_ops_length_le pivot state start
    change (eliminateCount pivot (start+1) count (eliminateAt pivot state start)).opsRev.length ≤ _
    omega
end Counting.StoredGaussian
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
variable {q : Nat}
def pivotAt (state : GaussianState q) (index : Nat) : GaussianState q :=
  if inside : index<q then pivotStep state ⟨index,inside⟩ else state
def pivotCount : Nat → Nat → GaussianState q → GaussianState q
  | _,0,state => state
  | start,count+1,state => pivotCount (start+1) count (pivotAt state start)
@[simp] theorem pivotAt_fin (state : GaussianState q) (pivot : Fin q) :
    pivotAt state pivot.val=pivotStep state pivot := by simp [pivotAt,pivot.isLt]
theorem pivotCount_range (start count : Nat) (state : GaussianState q) :
    pivotCount start count state=(List.range' start count).foldl pivotAt state := by
  induction count generalizing start state with
  | zero => rfl
  | succ count ih => simp only [pivotCount,List.range'_succ,List.foldl_cons,ih]
private theorem map_finRange_val (q : Nat) : (List.finRange q).map Fin.val=List.range q := by
  apply List.ext_getElem (by simp)
  intro i leftBound rightBound
  simp
theorem pivotCount_full (state : GaussianState q) :
    pivotCount 0 q state=(List.finRange q).foldl pivotStep state := by
  rw [pivotCount_range,←List.range_eq_range',←map_finRange_val,List.foldl_map]
  have equal : (fun (state : GaussianState q) (pivot : Fin q) => pivotAt state pivot.val)=pivotStep := by
    funext state pivot;exact pivotAt_fin state pivot
  rw [equal]
theorem pivotCount_runGaussian (system : RationalSystem q) :
    pivotCount 0 q ⟨system,[],true⟩=runGaussian system := by
  rw [pivotCount_full]
  simp only [runGaussian,materialize_eq]
theorem pivotCount_add (start first second : Nat) (state : GaussianState q) :
    pivotCount start (first+second) state=pivotCount (start+first) second (pivotCount start first state) := by
  induction first generalizing start state with
  | zero => simp [pivotCount]
  | succ first ih =>
    simp only [Nat.succ_add,pivotCount,ih]
    congr 1
end Counting.StoredGaussian
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianDirectSolve
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
open DirectedCounting.GaussianGeneratorCompleteness
variable {q : Nat}
theorem pivotStep_processed (state : GaussianState q) (pivot : Fin q)
    (processed : state.ok=true → ProcessedColumns state.system.coeff pivot.val)
    (success : (pivotStep state pivot).ok=true) :
    ProcessedColumns (pivotStep state pivot).system.coeff (pivot.val+1) := by
  by_cases active : state.ok=true
  · have previous := processed active
    cases found : findPivot? state.system pivot with
    | none => simp [pivotStep,active,found,GaussianState.fail] at success
    | some row =>
      have rowProperty := findPivot?_some_property state.system pivot row found
      let swapped := state.emit (.swap pivot row)
      have swappedValue : swapped.system.coeff pivot pivot=state.system.coeff row pivot := by
        simp [swapped,GaussianState.emit,applyRowOp,RowOp.transform]
      have nonzero : swapped.system.coeff pivot pivot ≠ 0 := by
        rw [swappedValue]
        exact rowProperty.2
      have swappedProcessed : ProcessedColumns swapped.system.coeff pivot.val := by
        simpa only [swapped,GaussianState.emit] using
          processedColumns_apply_swap state.system previous pivot row (Nat.le_refl _) rowProperty.1
      let normalized := swapped.emit (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
      have normalizedOk : normalized.ok=true := active
      have normalizedProcessed : ProcessedColumns normalized.system.coeff pivot.val := by
        simpa only [normalized,GaussianState.emit] using
          processedColumns_apply_scale swapped.system swappedProcessed pivot (Nat.le_refl _)
            (swapped.system.coeff pivot pivot)⁻¹
      have normalizedPivot : normalized.system.coeff pivot pivot=1 := by
        simp [normalized,GaussianState.emit,applyRowOp,RowOp.transform,nonzero]
      let next := eliminateRows pivot (List.finRange q) normalized
      have nextProcessed : ProcessedColumns next.system.coeff pivot.val :=
        eliminateRows_processedColumns pivot (List.finRange q) normalized (Nat.le_refl _) normalizedProcessed
      have nextColumn : ∀ r : Fin q,next.system.coeff r pivot=if r=pivot then 1 else 0 :=
        eliminateRows_finRange_pivot_column pivot normalized normalizedOk normalizedPivot
      have same : pivotStep state pivot=next := by
        simp [pivotStep,active,found,swapped,nonzero,normalized,next]
      rw [same]
      exact processedColumns_succ_of_pivot_column next.system.coeff pivot nextProcessed nextColumn
  · simp [pivotStep,active] at success
theorem fold_processed (pivots : List (Fin q)) (k : Nat)
    (consecutive : ConsecutiveFrom k pivots) (state : GaussianState q)
    (processed : state.ok=true → ProcessedColumns state.system.coeff k)
    (success : (pivots.foldl pivotStep state).ok=true) :
    ProcessedColumns (pivots.foldl pivotStep state).system.coeff (k+pivots.length) := by
  induction pivots generalizing k state with
  | nil => simpa only [List.foldl_nil,List.length_nil,Nat.add_zero] using processed success
  | cons pivot rest ih =>
    obtain ⟨value,remaining⟩ := consecutiveFrom_cons consecutive
    have nextProcessed : (pivotStep state pivot).ok=true →
        ProcessedColumns (pivotStep state pivot).system.coeff (k+1) := by
      intro ok
      have initial : state.ok=true → ProcessedColumns state.system.coeff pivot.val := by
        simpa only [value] using processed
      simpa only [value] using pivotStep_processed state pivot initial ok
    have result := ih (k+1) remaining (pivotStep state pivot) nextProcessed success
    simpa only [List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using result
theorem runGaussian_coeff_eq_one_of_ok (system : RationalSystem q)
    (success : (runGaussian system).ok=true) : (runGaussian system).system.coeff=1 := by
  apply processedColumns_full_eq_one
  have result := fold_processed (List.finRange q) 0 consecutiveFrom_finRange
    ({system:=system,opsRev:=[],ok:=true} : GaussianState q)
    (by intro _ col before;omega) success
  simpa only [runGaussian,List.length_finRange,Nat.zero_add] using result
end Counting.GaussianDirectSolve
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver
open DirectedCounting.GaussianGeneratorCompleteness
variable {q : Nat}
theorem solve_eq_direct (system : RationalSystem q) :
    solve? system=if (runGaussian system).ok then some (runGaussian system).system.rhs else none := by
  rw [solve?]
  split_ifs with success
  · rw [verifyTranscript_eq,runGaussian_eq]
    have active : (RationalSystem.runGaussian system).ok=true := by
      simpa only [runGaussian_eq] using success
    have identity := GaussianDirectSolve.runGaussian_coeff_eq_one_of_ok system active
    have certified := runGaussian_stateCertified system
    simp only [RationalSystem.verifyTranscript,certified.1,certified.2,identity,and_self,if_true]
  · rfl
end Counting.StoredGaussian
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms Arithmetic
set_option backward.isDefEq.respectTransparency false
def accumulatorFile (first second reversed framed : List Bool) : Store 2:=
  ![first,second,reversed,framed]
def accumulate : Routine 2:=sequence (ofProgram (Binary.addProgram 1 0 1 2))
  (sequence (ofProgram (Normalize.reversedProgram 2 2 3))
    (ofProgram (unframeProgram 1 3 0 1)))
theorem sum_bits_length (first second : List Bool) :
    (Encoding.value first+Encoding.value second).bits.length≤ first.length+second.length+1:=by
  have normalized:=normalize_length_le (addBits false first second)
  rw [normalize_eq_bits,addBits_value] at normalized
  simp only [Bool.toNat_false,Nat.add_zero] at normalized
  exact normalized.trans (addBits_length false first second)
theorem accumulate_executes (first second : List Bool) :
    ∃ time ≤ 11*(first.length+second.length)+20,
      Executes accumulate (accumulatorFile first second [] []) time
        (accumulatorFile (Encoding.value first+Encoding.value second).bits [] [] []):=by
  obtain ⟨addTime,addBound,added⟩:=binary_add_executes 1 0 1 2 (by decide) (by decide) (by decide)
    (accumulatorFile first second [] [])
  let sum:=addBits false first second
  have addStore : Function.update (Function.update (Function.update
      (accumulatorFile first second [] []) 0 []) 1 []) 2
      ((addBits false first second).reverse++[])=accumulatorFile [] [] sum.reverse []:=by
    funext r;fin_cases r <;> simp [accumulatorFile,sum]
  change Executes (ofProgram (Binary.addProgram 1 0 1 2)) (accumulatorFile first second [] []) addTime
    (Function.update (Function.update (Function.update (accumulatorFile first second [] []) 0 []) 1 []) 2
      ((addBits false first second).reverse++[])) at added
  rw [addStore] at added
  have formatted:=Normalize.reversed_executes 2 2 3 (by decide) (accumulatorFile [] [] sum.reverse [])
  have source : accumulatorFile [] [] sum.reverse [] 2=sum.reverse:=rfl
  have target : accumulatorFile [] [] sum.reverse [] 3=[]:=rfl
  rw [source,target,List.reverse_reverse,normalize_eq_bits,List.append_nil] at formatted
  have sumValue : Encoding.value sum=Encoding.value first+Encoding.value second:=by
    simp only [sum,addBits_value,Bool.toNat_false,Nat.add_zero]
  rw [sumValue] at formatted
  let result:=Encoding.value first+Encoding.value second
  have formatStore : Function.update (Function.update (accumulatorFile [] [] sum.reverse []) 2 []) 3
      (Encoding.frame result.bits)=accumulatorFile [] [] [] (Encoding.frame result.bits):=by
    funext r;fin_cases r <;> rfl
  rw [formatStore] at formatted
  let before:=accumulatorFile [] [] [] (Encoding.frame result.bits)
  have parsed:=unframe_canonical_executes 1 3 0 1 (by decide) (by decide) (by decide)
    before result.bits [] (by simp [before,accumulatorFile]) rfl
  have decoding : Executes (ofProgram (unframeProgram 1 3 0 1)) before (5*result.bits.length+2)
      (accumulatorFile result.bits [] [] []):=by
    convert parsed using 1
    funext r;fin_cases r <;> simp [before,accumulatorFile]
  have stripBound:=Normalize.stripCost_le sum.reverse
  simp only [List.length_reverse] at stripBound
  have sumBound:=addBits_length false first second
  have outputBound:=sum_bits_length first second
  change addTime≤3*(first.length+second.length)+3 at addBound
  exact ⟨_,by dsimp only [sum,result] at stripBound ⊢;omega,
    added.sequence (formatted.sequence decoding)⟩
def accumulateAt {registers : Nat} (roles : Fin 4 ↪ Fin (registers+2)) : Routine registers:=
  mapRegisters roles accumulate
theorem accumulateAt_executes {registers : Nat} (roles : Fin 4 ↪ Fin (registers+2))
    (store : Store registers) (emptyReversed : store (roles 2)=[]) (emptyFramed : store (roles 3)=[]) :
    ∃ time ≤ 11*((store (roles 0)).length+(store (roles 1)).length)+20,
      Executes (accumulateAt roles) store time
        (Function.update (Function.update store (roles 0)
          (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits) (roles 1) []):=by
  obtain ⟨time,bound,ran⟩:=accumulate_executes (store (roles 0)) (store (roles 1))
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame accumulate roles store _
    (accumulatorFile (store (roles 0)) (store (roles 1)) [] [])
    (accumulatorFile (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits [] [] [])
    time _ _ _ ran
  · funext r;fin_cases r <;> simp [accumulatorFile,emptyReversed,emptyFramed]
  · intro r;fin_cases r <;> simp [accumulatorFile,roles.injective.eq_iff,emptyReversed,emptyFramed]
  · intro r outside
    have zero : r≠roles 0:=fun equal=>outside 0 equal.symm
    have one : r≠roles 1:=fun equal=>outside 1 equal.symm
    simp [zero,one]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def countAccumulatorRoles : Fin 4 ↪ Fin 21:=⟨![19,20,2,3],by decide⟩
def countItem : Routine 19:=sequence (ofProgram (unframeProgram 18 17 20 4))
  (sequence (DagValidation.emptyFlag 20 1)
    (sequence (negateFlag 19 1)
      (sequence (ofProgram (combineFlagsProgram 19 1)) (accumulateAt countAccumulatorRoles))))
def countItemStore (store : Store 19) (accepted : Bool) (tail suffix : List Bool) (total value : Nat) : Store 19:=
  Function.update (Function.update (Function.update store 17 suffix) 19 (total+value).bits)
    1 ((accepted && decide (0<value))::tail)
theorem countItem_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e20 : store 20=[])
    (total value : Nat) (accumulator : store 19=total.bits) (suffix : List Bool)
    (input : store 17=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 40*((store 17).length+total.size+1),
      Executes countItem store time (countItemStore store accepted tail suffix total value):=by
  have parsing:=unframe_canonical_executes 18 17 20 4 (by decide) (by decide) (by decide)
    store value.bits suffix input e4
  rw [e20,List.append_nil] at parsing
  let parsed:=Function.update (Function.update store 17 suffix) 20 value.bits
  have checking:=DagValidation.emptyFlag_executes (20:Fin 21) 1 parsed
  have valueAt : parsed 20=value.bits:=by simp [parsed]
  have statusAt : parsed 1=accepted::tail:=by simp [parsed,status]
  rw [valueAt,statusAt] at checking
  let flagged:=Function.update parsed 1 (decide (value.bits=[])::accepted::tail)
  have negating:=negateFlag_executes 19 1 flagged (decide (value.bits=[])) (accepted::tail)
    (by simp [flagged])
  let inverted:=Function.update flagged 1 ((!decide (value.bits=[]))::accepted::tail)
  have combining:=combineFlags_executes 19 1 inverted accepted (!decide (value.bits=[])) tail
    (by simp [inverted])
  have emptyIff : value.bits=[] ↔ value=0:=by
    constructor
    · intro empty
      have evaluated:=congrArg Encoding.value empty
      simpa only [Encoding.value_bits,Encoding.value] using evaluated
    · intro zero;subst value;rfl
  have positivity : (!decide (value.bits=[]))=decide (0<value):=by
    simp [emptyIff,Nat.pos_iff_ne_zero]
  have joined : Function.update inverted 1 ((accepted && !decide (value.bits=[]))::tail)=
      Function.update parsed 1 ((accepted && decide (0<value))::tail):=by
    simp only [inverted,flagged,Function.update_idem,positivity]
  rw [joined] at combining
  let checked:=Function.update parsed 1 ((accepted && decide (0<value))::tail)
  obtain ⟨sumTime,sumBound,adding⟩:=accumulateAt_executes countAccumulatorRoles checked
    (by simp [countAccumulatorRoles,checked,parsed,e2])
    (by simp [countAccumulatorRoles,checked,parsed,e3])
  have first : checked (countAccumulatorRoles 0)=total.bits:=by
    simp [countAccumulatorRoles,checked,parsed,accumulator]
  have second : checked (countAccumulatorRoles 1)=value.bits:=by
    simp [countAccumulatorRoles,checked,parsed]
  rw [first,second,Encoding.value_bits,Encoding.value_bits] at adding
  rw [first,second,Encoding.bits_length,Encoding.bits_length] at sumBound
  have final : Function.update (Function.update checked (countAccumulatorRoles 0) (total+value).bits)
      (countAccumulatorRoles 1) []=countItemStore store accepted tail suffix total value:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r19 : r=19 <;> by_cases r20 : r=20 <;>
      simp [countAccumulatorRoles,checked,parsed,countItemStore,r1,r17,r19,r20,e20]
  rw [final] at adding
  have valueLength : value.size≤(store 17).length:=by
    rw [input,List.length_append,Encoding.natural_length]
    omega
  have emptyCost : DagValidation.emptyFlagCost value.bits≤3:=by
    unfold DagValidation.emptyFlagCost;split_ifs <;> omega
  refine ⟨_,?_,parsing.sequence (checking.sequence (negating.sequence (combining.sequence adding)))⟩
  rw [Encoding.bits_length]
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def positiveCounts (values : List Nat) : Bool:=values.all (fun value=>decide (0<value))
theorem nat_add_size_le (first second : Nat) : (first+second).size≤ first.size+second.size+1:=by
  simpa only [Encoding.value_bits,Encoding.bits_length] using sum_bits_length first.bits second.bits
def countValuesStore (store : Store 19) (accepted : Bool) (tail suffix : List Bool)
    (total : Nat) (values : List Nat) : Store 19:=
  Function.update (Function.update (Function.update (Function.update store 18 []) 17 suffix)
    19 (total+values.sum).bits) 1 ((accepted && positiveCounts values)::tail)
theorem countValues_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e20 : store 20=[])
    (total : Nat) (accumulator : store 19=total.bits) (values : List Nat) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 18=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(40*((store 17).length+total.size+1)+2)+1,
      Executes (forEach 18 countItem) store time (countValuesStore store accepted tail suffix total values):=by
  induction values generalizing store accepted total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 18=[]:=counter.trans emptyBits
    have source : store 17=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (18:Fin 21) countItem store empty
    have final : countValuesStore store accepted tail suffix total []=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;>
        simp [countValuesStore,positiveCounts,r1,r17,r18,r19,status,empty,source,accumulator]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons value values ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      let consumed:=Function.update store 18 bits
      let remaining:=Encoding.sequence Encoding.natural values++suffix
      have headInput : consumed 17=Encoding.natural.encode value++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (17:Fin 21)≠18),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=countItem_executes consumed accepted tail
        (by simp [consumed,status]) (by simp [consumed,e2]) (by simp [consumed,e3])
        (by simp [consumed,e4]) (by simp [consumed,e20]) total value (by simp [consumed,accumulator])
        remaining headInput
      let middle:=countItemStore consumed accepted tail remaining total value
      let nextAccepted:=accepted && decide (0<value)
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted
        (by simp [middle,countItemStore,nextAccepted])
        (by simp [middle,countItemStore,consumed,e2]) (by simp [middle,countItemStore,consumed,e3])
        (by simp [middle,countItemStore,consumed,e4]) (by simp [middle,countItemStore,consumed,e20])
        (total+value) (by simp [middle,countItemStore]) (by simp [middle,countItemStore,remaining])
        bits (by simp [middle,countItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (18:Fin 21) countItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : countValuesStore middle nextAccepted tail suffix (total+value) values=
          countValuesStore store accepted tail suffix total (value::values):=by
        funext r
        by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;>
          simp [countValuesStore,positiveCounts,middle,countItemStore,consumed,nextAccepted,
            r1,r17,r18,r19,Bool.and_assoc,Nat.add_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have sourceSame : consumed 17=store 17:=by simp [consumed]
        rw [sourceSame] at bodyBound
        have sourceSize : (middle 17).length+(total+value).size≤(store 17).length+total.size:=by
          have addedSize:=nat_add_size_le total value
          rw [input]
          simp only [middle,countItemStore,Function.update_of_ne (by decide : (17:Fin 21)≠1),
            Function.update_of_ne (by decide : (17:Fin 21)≠19),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          omega
        have tailLimit : tailTime≤ values.length*(40*((store 17).length+total.size+1)+2)+1:=by
          apply tailBound.trans
          gcongr
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def countsHeaderRoles : FullListWorkspace 4:=⟨![17,1,0,4,18,5,8,9,6,10,11,7,12,13,14,15,16],by decide⟩
def countsPrefix : Routine 19:=sequence (readListHeader 4 countsHeaderRoles)
  (sequence (ofProgram (ListPrograms.copyProgram 18 18 0 4)) (forEach 18 countItem))
def countsPrefixStore (store : Store 19) (accepted : Bool) (tail suffix : List Bool)
    (total : Nat) (values : List Nat) : Store 19:=
  Function.update (Function.update (Function.update (Function.update store 17 suffix)
    0 (List.replicate values.length true)) 19 (total+values.sum).bits)
      1 ((accepted && positiveCounts values)::tail)
theorem countsPrefix_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 21,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e20 : store 20=[])
    (total : Nat) (accumulator : store 19=total.bits) (values : List Nat) (suffix : List Bool)
    (input : store 17=(Encoding.list Encoding.natural).encode values++suffix) :
    ∃ time ≤ 2000*((store 17).length+total.size+1)^3,
      Executes countsPrefix store time (countsPrefixStore store accepted tail suffix total values):=by
  have positive (value : Nat) : 0<(Encoding.natural.encode value).length:=by
    simp only [Encoding.natural_length];omega
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (countsHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [countsHeaderRoles,work,e18]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 4 countsHeaderRoles store accepted tail
    status headerWork Encoding.natural positive values suffix input
  let ready:=Function.update (Function.update store 17 (Encoding.sequence Encoding.natural values++suffix))
    18 (List.replicate values.length true)
  have copying:=copy_executes 18 18 0 4 (by decide) (by decide) (by decide) ready (by simp [ready,work])
  have count : ready 18=List.replicate values.length true:=by simp [ready]
  have empty : ready 0=[]:=by simp [ready,work]
  rw [count,empty,List.append_nil,List.length_replicate] at copying
  let copied:=Function.update ready 0 (List.replicate values.length true)
  obtain ⟨loopTime,loopBound,loopRun⟩:=countValues_executes copied accepted tail
    (by simp [copied,ready,status]) (by simp [copied,ready,work]) (by simp [copied,ready,work])
    (by simp [copied,ready,work]) (by simp [copied,ready,e20]) total (by simp [copied,ready,accumulator])
    values suffix (by simp [copied,ready]) (List.replicate values.length true)
    (by simp [copied,ready]) (by simp)
  have final : countValuesStore copied accepted tail suffix total values=countsPrefixStore store accepted tail suffix total values:=by
    funext r
    by_cases r0 : r=0 <;> by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r18 : r=18 <;>
      by_cases r19 : r=19 <;>
      simp [countValuesStore,countsPrefixStore,copied,ready,r0,r1,r17,r18,r19,e18]
  rw [final] at loopRun
  have shorter : (copied 17).length≤(store 17).length:=by
    rw [input]
    change (Encoding.sequence Encoding.natural values++suffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++suffix).length
    simp only [List.length_append]
    omega
  have countBound : values.length≤(store 17).length:=by
    have count:=VerifiedParser.sequence_count_le positive values
    rw [input]
    change values.length≤((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++suffix).length
    simp only [List.length_append]
    omega
  let S:=(store 17).length+total.size+1
  have spos : 1≤ S:=by dsimp only [S];omega
  have countS : values.length≤ S:=by dsimp only [S];omega
  have inputS : (copied 17).length+total.size+1≤ S:=by dsimp only [S];omega
  have loopLimit : loopTime≤40*S^2+2*S+1:=by
    have bounded : loopTime≤ S*(40*S+2)+1:=loopBound.trans (by gcongr)
    nlinarith
  change headerTime≤1820*((store 17).length+1)^3 at headerBound
  have headerLimit : headerTime≤1820*S^3:=by apply headerBound.trans;gcongr;dsimp only [S];omega
  have square : S^2≤ S^3:=Nat.pow_le_pow_right spos (by decide)
  have linear : S≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^3:=Nat.one_le_pow _ _ spos
  exact ⟨headerTime+1+(5*values.length+2+1+loopTime),by change _≤2000*S^3;omega,
    headerRun.sequence (copying.sequence loopRun)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.AuditSum
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def file (source candidate values count total flag : List Bool) : Store 22 :=
  fun r=>if r=17 then source else if r=21 then candidate else if r=22 then values
    else if r=0 then count else if r=19 then total else if r=1 then flag else []
def countsRoles : Fin 21 ↪ Fin 24 :=
  ⟨fun i=>⟨i.val,by omega⟩,by intro a b eq;exact Fin.ext (congrArg (fun i:Fin 24=>i.val) eq)⟩
def equalityRoles : Fin 6 ↪ Fin 24 := ⟨![19,21,1,2,3,4],by decide⟩
abbrev check : Routine 22 := sequence (pushBit 1 true)
  (sequence (ofProgram (ListPrograms.copyProgram 21 22 17 4))
    (sequence (relocate RealizabilityCheck.countsPrefix countsRoles)
      (sequence (Compare.preservingEquality 18 equalityRoles)
        (sequence (ofProgram (combineFlagsProgram 22 1))
          (sequence (clear 0) (clear 19))))))
def accepts (values : List Nat) (candidate : Nat) : Bool :=
  RealizabilityCheck.positiveCounts values && decide (values.sum=candidate)
private theorem sum_size (values : List Nat) :
    values.sum.size≤(Encoding.sequence Encoding.natural values).length := by
  induction values with
  | nil => decide
  | cons value values ih =>
    have bounded := RealizabilityCheck.nat_add_size_le value values.sum
    simp only [List.sum_cons,Encoding.sequence,List.length_append,Encoding.natural_length]
    omega
theorem check_executes (values : List Nat) (candidate : Nat) :
    ∃ time≤3000*(((Encoding.list Encoding.natural).encode values).length+candidate.size+1)^3,
      Executes check (file [] candidate.bits ((Encoding.list Encoding.natural).encode values) [] [] []) time
        (file [] candidate.bits ((Encoding.list Encoding.natural).encode values) [] [] [accepts values candidate]) := by
  let word := (Encoding.list Encoding.natural).encode values
  let start := file [] candidate.bits word [] [] []
  let flagged := file [] candidate.bits word [] [] [true]
  have a := pushBit_executes (1:Fin 24) true start
  have as' : Function.update start 1 (true::start 1)=flagged := by
    funext r;fin_cases r <;> simp [start,flagged,file]
  rw [as'] at a
  let copied := file word candidate.bits word [] [] [true]
  have b := copy_executes 21 (22:Fin 24) 17 4 (by decide) (by decide) (by decide) flagged rfl
  have bs : Function.update flagged 17 (flagged 22++flagged 17)=copied := by
    funext r;fin_cases r <;> simp [flagged,copied,file]
  rw [bs] at b
  change Executes _ flagged (5*word.length+2) copied at b
  let inner : Store 19 := fun r=>if r=17 then word else if r=1 then [true] else []
  obtain ⟨sumTime,sumBound,c0⟩ := RealizabilityCheck.countsPrefix_executes inner true [] rfl
    (by
      intro r bound ne
      have other : r≠17 := by intro equal;subst r;norm_num at bound
      simp [inner,ne,other])
    rfl rfl 0 rfl values [] (by simp [inner,word])
  let counted := file [] candidate.bits word (List.replicate values.length true) values.sum.bits
    [RealizabilityCheck.positiveCounts values]
  have c : Executes (relocate RealizabilityCheck.countsPrefix countsRoles) copied sumTime counted := by
    apply relocate_executes_frame RealizabilityCheck.countsPrefix countsRoles copied counted inner
      (RealizabilityCheck.countsPrefixStore inner true [] [] 0 values) sumTime _ _ _ c0
    · funext r;fin_cases r <;> simp [countsRoles,copied,file,inner]
    · intro r;fin_cases r <;> simp [countsRoles,counted,file,RealizabilityCheck.countsPrefixStore,inner]
    · intro r outside
      have bound : 21≤ r.val := by
        by_contra h
        have small : r.val<21 := by omega
        exact outside ⟨r.val,small⟩ (Fin.ext rfl)
      have r0 : r≠0 := by intro eq;subst r;norm_num at bound
      have r1 : r≠1 := by intro eq;subst r;norm_num at bound
      have r17 : r≠17 := by intro eq;subst r;norm_num at bound
      have r19 : r≠19 := by intro eq;subst r;norm_num at bound
      simp [copied,counted,file,r0,r1,r17,r19]
  have d := Compare.preservingEquality_executes 18 equalityRoles counted rfl rfl rfl
  have first : counted (equalityRoles 0)=values.sum.bits := rfl
  have second : counted (equalityRoles 1)=candidate.bits := rfl
  have flag : counted (equalityRoles 2)=[RealizabilityCheck.positiveCounts values] := rfl
  rw [first,second,flag] at d
  have bitsEq : values.sum.bits=candidate.bits ↔ values.sum=candidate := by
    constructor
    · intro eq;simpa only [Encoding.value_bits] using congrArg Encoding.value eq
    · intro eq;rw [eq]
  simp only [bitsEq] at d
  let compared := file [] candidate.bits word (List.replicate values.length true) values.sum.bits
    [decide (values.sum=candidate),RealizabilityCheck.positiveCounts values]
  have ds : Function.update counted (equalityRoles 2)
      [decide (values.sum=candidate),RealizabilityCheck.positiveCounts values]=compared := by
    funext r;fin_cases r <;> simp [equalityRoles,counted,compared,file]
  rw [ds] at d
  let joined := file [] candidate.bits word (List.replicate values.length true) values.sum.bits [accepts values candidate]
  have e := combineFlags_executes 22 (1:Fin 24) compared
    (RealizabilityCheck.positiveCounts values) (decide (values.sum=candidate)) [] rfl
  have es : Function.update compared 1 [accepts values candidate]=joined := by
    funext r;fin_cases r <;> simp [compared,joined,file]
  change Executes _ _ 3 (Function.update compared 1 [accepts values candidate]) at e
  rw [es] at e
  let noCount := file [] candidate.bits word [] values.sum.bits [accepts values candidate]
  have f := clear_executes (0:Fin 24) joined
  have fs : Function.update joined 0 []=noCount := by
    funext r;fin_cases r <;> simp [joined,noCount,file]
  have countAt : joined 0=List.replicate values.length true := rfl
  rw [countAt,List.length_replicate] at f
  rw [fs] at f
  have g := clear_executes (19:Fin 24) noCount
  have gs : Function.update noCount 19 []=file [] candidate.bits word [] [] [accepts values candidate] := by
    funext r;fin_cases r <;> simp [noCount,file]
  change Executes _ _ (values.sum.bits.length+1) _ at g
  rw [gs] at g
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence g)))))⟩
  have sumLength := sum_size values
  have countLength := VerifiedParser.sequence_count_le (codec:=Encoding.natural)
    (fun value=>by rw [Encoding.natural_length];omega) values
  have sequenceLength : (Encoding.sequence Encoding.natural values).length≤ word.length := by
    change _≤(Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values).length
    rw [List.length_append];omega
  have compareCost := Compare.preservingCost_le values.sum.bits candidate.bits
  simp only [Encoding.bits_length] at compareCost ⊢
  change sumTime≤2000*(word.length+1)^3 at sumBound
  let size := word.length+candidate.size+1
  have raised : (word.length+1)^3≤ size^3 := Nat.pow_le_pow_left (by dsimp only [size];omega) 3
  have linear : size≤ size^3 := Nat.le_self_pow (by decide) _
  have one : 1≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  change _≤3000*size^3
  have wordSize : word.length≤ size := by dsimp only [size];omega
  have candidateSize : candidate.size≤ size := by dsimp only [size];omega
  omega
end Counting.StackMachine.AuditSum
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditSum
theorem positive_of_conversion (values : Array Rat) (natural : Array Nat)
    (converted : Executable.positiveNaturals? values=some natural) :
    RealizabilityCheck.positiveCounts natural.toList=true := by
  obtain ⟨size,positive⟩ := Executable.positiveNaturals_sound values natural converted
  unfold RealizabilityCheck.positiveCounts
  apply List.all_eq_true.mpr
  intro value member
  obtain ⟨index,bound,equal⟩ := List.mem_iff_getElem.mp member
  have ni : index<natural.size := by simpa only [Array.length_toList] using bound
  have vi : index<values.size := by omega
  have p := (positive ⟨index,vi⟩).1
  simp only [Array.getElem?_eq_getElem ni,Option.getD_some] at p
  have equal' : natural[index]=value := by simpa using equal
  simpa only [decide_eq_true_eq,←equal'] using p
theorem accepts_after_conversion (values : Array Rat) (natural : Array Nat)
    (converted : Executable.positiveNaturals? values=some natural) (candidate : Nat) :
    accepts natural.toList candidate=decide (natural.toList.sum=candidate) := by
  simp [accepts,positive_of_conversion values natural converted]
theorem failed_sum_rejects (vista : Executable.Vista) (candidate last anchor : Nat)
    (values : Array Rat) (natural : Array Nat)
    (converted : Executable.positiveNaturals? values=some natural)
    (rejected : accepts natural.toList candidate=false) :
    Executable.auditSuffix? vista candidate last anchor (some values)=none := by
  rw [accepts_after_conversion values natural converted] at rejected
  have different : natural.sum≠candidate := by simpa only [Array.sum_toList,decide_eq_false_iff_not] using rejected
  simp [Executable.auditSuffix?,converted,different]
end Counting.StackMachine.AuditSum
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def assignRoles : Fin 6 ↪ Fin 37 := ⟨![35,31,21,2,3,4],by decide⟩
abbrev assignNode : Routine 35 := sequence (ofProgram (unframeProgram 34 36 21 4))
  (FieldAccess.writePayload 31 assignRoles)
theorem assignNode_executes (store : Store 35) (weights : Array Nat) (index value : Nat)
    (inside : index<weights.size) (suffix : List Bool)
    (source : store 36=Encoding.natural.encode value++suffix)
    (array : store 35=(Encoding.array Encoding.natural).encode weights)
    (counter : store 31=List.replicate (index+1) true)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e21 : store 21=[]) :
    ∃ time ≤ 5*(store 35).length+3*(index+1)+22*value.size+24,
      Executes assignNode store time
        (Function.update (Function.update (Function.update store 36 suffix) 31 []) 35
          ((Encoding.array Encoding.natural).encode (weights.setIfInBounds index value))) := by
  have parsed := unframe_canonical_executes 34 (36:Fin 37) 21 4
    (by decide) (by decide) (by decide) store value.bits suffix source e4
  rw [e21,List.append_nil] at parsed
  let ready := Function.update (Function.update store 36 suffix) 21 value.bits
  obtain ⟨time,bounded,ran⟩ := FieldAccess.writePayload_executes 31 assignRoles ready
    (by simp [assignRoles,ready,e2]) (by simp [assignRoles,ready,e3]) (by simp [assignRoles,ready,e4])
  have sourceAt : ready (assignRoles 0)=(Encoding.array Encoding.natural).encode weights := by
    simp [assignRoles,ready,array]
  have counterAt : ready (assignRoles 1)=List.replicate (index+1) true := by
    simp [assignRoles,ready,counter]
  have payloadAt : ready (assignRoles 2)=value.bits := by simp [assignRoles,ready]
  have output : FieldAccess.writePayloadResult assignRoles ready=
      Function.update (Function.update (Function.update store 36 suffix) 31 []) 35
        ((Encoding.array Encoding.natural).encode (weights.setIfInBounds index value)) := by
    unfold FieldAccess.writePayloadResult
    rw [sourceAt,counterAt,payloadAt,List.length_replicate]
    change Function.update (Function.update (Function.update ready 31 []) 21 []) 35
      (FieldAccess.replaceFieldWord ((Encoding.array Encoding.natural).encode weights) (index+1)
        (Encoding.natural.encode value))=_
    rw [FieldAccess.replaceFieldWord_naturalArray weights index value inside]
    funext target
    by_cases a : target=35 <;> by_cases b : target=31 <;> by_cases c : target=21 <;>
      simp [ready,a,b,c,e21]
  rw [output] at ran
  refine ⟨_,?_,parsed.sequence ran⟩
  rw [sourceAt,counterAt,payloadAt,List.length_replicate,Encoding.bits_length,←array] at bounded
  simp only [Encoding.bits_length]
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev assignCurrent : Routine 35 := sequence (ofProgram (ListPrograms.copyProgram 34 18 31 4))
  (sequence (pushBit 31 true) assignNode)
theorem assignCurrent_executes (store : Store 35) (weights : Array Nat) (index value : Nat)
    (inside : index<weights.size) (suffix : List Bool)
    (source : store 36=Encoding.natural.encode value++suffix)
    (array : store 35=(Encoding.array Encoding.natural).encode weights)
    (counter : store 18=List.replicate index true)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e21 : store 21=[]) (e31 : store 31=[]) :
    ∃ time ≤ 5*(store 35).length+8*index+22*value.size+32,
      Executes assignCurrent store time
        (Function.update (Function.update store 36 suffix) 35
          ((Encoding.array Encoding.natural).encode (weights.setIfInBounds index value))) := by
  have copied := copy_executes 34 (18:Fin 37) 31 4
    (by decide) (by decide) (by decide) store e4
  rw [counter,e31,List.append_nil,List.length_replicate] at copied
  let first := Function.update store 31 (List.replicate index true)
  have pushed := pushBit_executes (31:Fin 37) true first
  have ready : Function.update first 31 (true::first 31)=
      Function.update store 31 (List.replicate (index+1) true) := by
    simp [first,List.replicate_succ]
  rw [ready] at pushed
  let prepared := Function.update store 31 (List.replicate (index+1) true)
  obtain ⟨time,bounded,assigned⟩ := assignNode_executes prepared weights index value inside suffix
    (by simpa [prepared] using source) (by simpa [prepared] using array) (by simp [prepared])
    (by simp [prepared,e2]) (by simp [prepared,e3]) (by simp [prepared,e4]) (by simp [prepared,e21])
  have finish : Function.update (Function.update (Function.update prepared 36 suffix) 31 []) 35
      ((Encoding.array Encoding.natural).encode (weights.setIfInBounds index value))=
      Function.update (Function.update store 36 suffix) 35
        ((Encoding.array Encoding.natural).encode (weights.setIfInBounds index value)) := by
    funext r
    by_cases a : r=31 <;> by_cases b : r=35 <;> by_cases c : r=36 <;> simp [prepared,a,b,c,e31]
  rw [finish] at assigned
  refine ⟨_,?_,copied.sequence (pushed.sequence assigned)⟩
  have sameArray : prepared 35=store 35 := by simp [prepared]
  rw [sameArray] at bounded
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev assignAvailable : Routine 35 := sequence (DagValidation.emptyFlag 36 31)
  (branchRoutine 31 (skip 35) assignCurrent)
def availableValues : List Nat → List Nat
  | [] => []
  | _::values => values
def availableWeights (weights : Array Nat) (index : Nat) : List Nat → Array Nat
  | [] => weights
  | value::_ => weights.setIfInBounds index value
theorem assignAvailable_executes (store : Store 35) (weights : Array Nat) (index : Nat)
    (inside : index<weights.size) (values : List Nat)
    (source : store 36=Encoding.sequence Encoding.natural values)
    (array : store 35=(Encoding.array Encoding.natural).encode weights)
    (counter : store 18=List.replicate index true)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e21 : store 21=[]) (e31 : store 31=[]) :
    ∃ time ≤ 5*(store 35).length+8*index+22*(store 36).length+40,
      Executes assignAvailable store time
        (Function.update (Function.update store 36 (Encoding.sequence Encoding.natural (availableValues values))) 35
          ((Encoding.array Encoding.natural).encode (availableWeights weights index values))) := by
  have checked := DagValidation.emptyFlag_executes (36:Fin 37) 31 store
  cases values with
  | nil =>
    have empty : store 36=[] := source
    simp only [empty,decide_true,e31] at checked
    let flagged := Function.update store 31 [true]
    have restored : Function.update flagged 31 []=store := by
      simp only [flagged,Function.update_idem]
      rw [←e31,Function.update_eq_self]
    have skipped : Executes (skip 35) (Function.update flagged 31 []) 0 store := by
      rw [restored];exact skip_executes store
    have branched := branch_executes_true (31:Fin 37) (skip 35) assignCurrent flagged store [] 0
      (by simp [flagged]) skipped
    have finish : Function.update (Function.update store 36 (Encoding.sequence Encoding.natural (availableValues []))) 35
        ((Encoding.array Encoding.natural).encode (availableWeights weights index []))=store := by
      simp only [availableValues,availableWeights,Encoding.sequence]
      rw [←empty,Function.update_eq_self,←array,Function.update_eq_self]
    rw [finish]
    refine ⟨_,?_,checked.sequence branched⟩
    simp only [DagValidation.emptyFlagCost,empty,if_true]
    omega
  | cons value values =>
    have nonempty : store 36≠[] := by
      intro equal
      have positive : 0<(Encoding.natural.encode value).length := by rw [Encoding.natural_length];omega
      have lengthEq := congrArg List.length source
      simp only [equal,Encoding.sequence,List.length_nil,List.length_append] at lengthEq
      omega
    simp only [nonempty,decide_false,e31] at checked
    let flagged := Function.update store 31 [false]
    have restored : Function.update flagged 31 []=store := by
      simp only [flagged,Function.update_idem]
      rw [←e31,Function.update_eq_self]
    obtain ⟨time,bounded,assigned⟩ := assignCurrent_executes store weights index value inside
      (Encoding.sequence Encoding.natural values) source array counter e2 e3 e4 e21 e31
    have assignedReady : Executes assignCurrent (Function.update flagged 31 []) time
        (Function.update (Function.update store 36 (Encoding.sequence Encoding.natural values)) 35
          ((Encoding.array Encoding.natural).encode (weights.setIfInBounds index value))) := by
      rw [restored];exact assigned
    have branched := branch_executes_false (31:Fin 37) (skip 35) assignCurrent flagged _ [] time
      (by simp [flagged]) assignedReady
    refine ⟨_,?_,checked.sequence branched⟩
    have valueBound : value.size ≤ (store 36).length := by
      rw [source,Encoding.sequence,List.length_append,Encoding.natural_length];omega
    simp only [DagValidation.emptyFlagCost,nonempty,if_false]
    omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def anchorSelectRoles : Fin 32 ↪ Fin 37 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 37=>r.val) equal)⟩
abbrev anchorChoice : Routine 35 := sequence (relocate selectedLevel anchorSelectRoles)
  (branchRoutine 31 assignAvailable (skip 35))
abbrev anchorItem : Routine 35 := sequence anchorChoice (pushBit 18 true)
def chosenValues (node : Executable.Node) (anchor : Nat) (values : List Nat) : List Nat :=
  if node.level=anchor then availableValues values else values
def chosenWeights (node : Executable.Node) (anchor : Nat) (weights : Array Nat) (index : Nat)
    (values : List Nat) : Array Nat :=
  if node.level=anchor then availableWeights weights index values else weights
def choiceStore (store : Store 35) (node : Executable.Node) (anchor : Nat)
    (weights : Array Nat) (index : Nat) (values : List Nat) : Store 35 :=
  Function.update (Function.update store 36 (Encoding.sequence Encoding.natural (chosenValues node anchor values))) 35
    ((Encoding.array Encoding.natural).encode (chosenWeights node anchor weights index values))
theorem anchorChoice_executes (store : Store 35) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 37,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e21 : store 21=[]) (e31 : store 31=[])
    (nodes : List Executable.Node) (index : Fin nodes.length) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : store 18=List.replicate index.val true)
    (anchor : Nat) (query : store 30=anchor.bits)
    (weights : Array Nat) (inside : index.val<weights.size)
    (array : store 35=(Encoding.array Encoding.natural).encode weights)
    (values : List Nat) (source : store 36=Encoding.sequence Encoding.natural values) :
    ∃ time ≤ 8000*((store 17).length+anchor.size+1)^4+
      5*(store 35).length+8*index.val+22*(store 36).length+42,
      Executes anchorChoice store time (choiceStore store nodes[index] anchor weights index.val values) := by
  let localStore : Store 30 := store ∘ anchorSelectRoles
  have localWork (r : Fin 32) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    apply work (anchorSelectRoles r) small
    intro equal;apply different
    exact Fin.ext (congrArg (fun i:Fin 37=>i.val) equal)
  obtain ⟨readTime,readBound,read⟩ := selectedLevel_executes localStore accepted tail status localWork e19
    nodes index suffix input (by change (store 18).length=index.val;rw [counter,List.length_replicate]) anchor query
  let flagged := Function.update store 31 [decide (nodes[index].level=anchor)]
  have a : Executes (relocate selectedLevel anchorSelectRoles) store readTime flagged := by
    apply relocate_executes_frame selectedLevel anchorSelectRoles _ _ _ _ readTime rfl _ _ read
    · intro r;fin_cases r <;> simp [flagged,localStore,anchorSelectRoles,e31]
    · intro r outside
      have n31 : r≠31 := by intro equal;subst r;exact outside 31 rfl
      simp [flagged,n31]
  have restored : Function.update flagged 31 []=store := by
    simp only [flagged,Function.update_idem]
    rw [←e31,Function.update_eq_self]
  by_cases selected : nodes[index.val].level=anchor
  · obtain ⟨time,bounded,body⟩ := assignAvailable_executes store weights index.val inside values source array counter
      (work _ (by decide) (by decide)) (work _ (by decide) (by decide))
      (work _ (by decide) (by decide)) e21 e31
    have result : Function.update (Function.update store 36 (Encoding.sequence Encoding.natural (availableValues values))) 35
        ((Encoding.array Encoding.natural).encode (availableWeights weights index.val values))=
        choiceStore store nodes[index] anchor weights index.val values := by
      simp [choiceStore,chosenValues,chosenWeights,selected]
    rw [result] at body
    have ready : Executes assignAvailable (Function.update flagged 31 []) time
        (choiceStore store nodes[index] anchor weights index.val values) := by
      rw [restored];exact body
    have b := branch_executes_true (31:Fin 37) assignAvailable (skip 35) flagged _ [] time
      (by simp [flagged,selected]) ready
    refine ⟨_,?_,a.sequence b⟩
    change readTime ≤ 8000*((store 17).length+anchor.size+1)^4 at readBound
    omega
  · have body : Executes (skip 35) (Function.update flagged 31 []) 0 store := by
      rw [restored];exact skip_executes store
    have b := branch_executes_false (31:Fin 37) assignAvailable (skip 35) flagged store [] 0
      (by simp [flagged,selected]) body
    have result : choiceStore store nodes[index] anchor weights index.val values=store := by
      simp only [choiceStore,chosenValues,chosenWeights,Fin.getElem_fin,selected,if_false]
      rw [←source,Function.update_eq_self,←array,Function.update_eq_self]
    rw [result]
    refine ⟨_,?_,a.sequence b⟩
    change readTime ≤ 8000*((store 17).length+anchor.size+1)^4 at readBound
    omega
theorem anchorItem_executes (store : Store 35) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 37,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e21 : store 21=[]) (e31 : store 31=[])
    (nodes : List Executable.Node) (index : Fin nodes.length) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : store 18=List.replicate index.val true)
    (anchor : Nat) (query : store 30=anchor.bits)
    (weights : Array Nat) (inside : index.val<weights.size)
    (array : store 35=(Encoding.array Encoding.natural).encode weights)
    (values : List Nat) (source : store 36=Encoding.sequence Encoding.natural values) :
    ∃ time ≤ 9000*((store 17).length+(store 35).length+(store 36).length+anchor.size+index.val+1)^4,
      Executes anchorItem store time
        (Function.update (choiceStore store nodes[index] anchor weights index.val values) 18
          (List.replicate (index.val+1) true)) := by
  obtain ⟨time,bounded,a⟩ := anchorChoice_executes store accepted tail status work e19 e21 e31
    nodes index suffix input counter anchor query weights inside array values source
  have b := pushBit_executes (18:Fin 37) true (choiceStore store nodes[index] anchor weights index.val values)
  have countAt : choiceStore store nodes[index] anchor weights index.val values 18=List.replicate index.val true := by
    simp [choiceStore,counter]
  rw [countAt,←List.replicate_succ] at b
  refine ⟨_,?_,a.sequence b⟩
  let size := (store 17).length+(store 35).length+(store 36).length+anchor.size+index.val+1
  have raised : ((store 17).length+anchor.size+1)^4 ≤ size^4 := Nat.pow_le_pow_left (by dsimp only [size];omega) 4
  have linear : size ≤ size^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ size^4 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  have s1 : (store 35).length ≤ size := by dsimp only [size];omega
  have s2 : (store 36).length ≤ size := by dsimp only [size];omega
  have s3 : index.val ≤ size := by dsimp only [size];omega
  change _ ≤ 9000*size^4
  omega
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
def anchorIndices (anchor start : Nat) : List Executable.Node → List Nat
  | [] => []
  | node::nodes => if node.level=anchor then start::anchorIndices anchor (start+1) nodes
      else anchorIndices anchor (start+1) nodes
def assignScan (anchor start : Nat) : List Executable.Node → List Nat → Array Nat → Array Nat
  | [],_,weights => weights
  | node::nodes,values,weights =>
      if node.level=anchor then match values with
        | [] => assignScan anchor (start+1) nodes [] weights
        | value::values => assignScan anchor (start+1) nodes values (weights.setIfInBounds start value)
      else assignScan anchor (start+1) nodes values weights
theorem assignScan_empty (anchor start : Nat) (nodes : List Executable.Node) (weights : Array Nat) :
    assignScan anchor start nodes [] weights=weights := by
  induction nodes generalizing start with
  | nil => rfl
  | cons node nodes ih => simp [assignScan,ih]
theorem assignScan_eq_entries (anchor start : Nat) (nodes : List Executable.Node)
    (values : List Nat) (weights : Array Nat) :
    assignScan anchor start nodes values weights=
      Executable.assignEntries ((anchorIndices anchor start nodes).zip values) weights := by
  induction nodes generalizing start values weights with
  | nil => rfl
  | cons node nodes ih =>
    by_cases selected : node.level=anchor
    · cases values with
      | nil => simp [assignScan_empty,Executable.assignEntries]
      | cons value values =>
        simpa only [assignScan,selected,if_true,anchorIndices,List.zip_cons_cons,
          Executable.assignEntries,List.foldl_cons,Array.set!_eq_setIfInBounds] using
          ih (start+1) values (weights.setIfInBounds start value)
    · simpa only [assignScan,selected,if_false,anchorIndices] using ih (start+1) values weights
theorem anchorIndices_range (vista : Executable.Vista) (anchor start : Nat) (nodes : List Executable.Node)
    (matched : ∀ i (inside : i<nodes.length),nodes[i]=vista.node (start+i)) :
    anchorIndices anchor start nodes=
      (List.range' start nodes.length).filter (fun i=>(vista.node i).level==anchor) := by
  induction nodes generalizing start with
  | nil => rfl
  | cons node nodes ih =>
    have first : node=vista.node start := by
      have result := matched 0 (by simp)
      simpa only [List.getElem_cons_zero,Nat.add_zero] using result
    have tail : ∀ i (inside : i<nodes.length),nodes[i]=vista.node ((start+1)+i) := by
      intro i inside
      have result := matched (i+1) (by simp only [List.length_cons];omega)
      simpa only [List.getElem_cons_succ,show start+(i+1)=start+1+i by omega] using result
    rw [anchorIndices,ih (start+1) tail,List.length_cons,List.range'_succ]
    by_cases selected : node.level=anchor <;> simp [←first,selected]
theorem anchorIndices_vista (vista : Executable.Vista) (anchor : Nat) :
    anchorIndices anchor 0 vista.nodes.toList=Executable.levelNodes vista anchor := by
  have result := anchorIndices_range vista anchor 0 vista.nodes.toList (by
    intro i inside
    simp only [Array.length_toList] at inside
    simp [Executable.Vista.node,Array.getElem?_eq_getElem inside])
  simpa only [Array.length_toList,←List.range_eq_range',Executable.levelNodes] using result
theorem assignScan_vista (vista : Executable.Vista) (anchor : Nat) (natural : Array Nat) (weights : Array Nat) :
    assignScan anchor 0 vista.nodes.toList natural.toList weights=
      Executable.assignEntries ((Executable.levelNodes vista anchor).zip natural.toList) weights := by
  rw [assignScan_eq_entries,anchorIndices_vista]
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem sequence_set_length_le {α : Type} (codec : Codec α) (values : List α)
    (index : Nat) (replacement : α) :
    (sequence codec (values.set index replacement)).length ≤
      (sequence codec values).length+(codec.encode replacement).length := by
  induction values generalizing index with
  | nil=>simp [sequence]
  | cons first rest ih=>
    cases index with
    | zero=>simp only [List.set_cons_zero,sequence,List.length_append];omega
    | succ index=>
      have bound:=ih index
      simp only [List.set_cons_succ,sequence,List.length_append]
      omega
theorem list_set_length_le {α : Type} (codec : Codec α) (values : List α)
    (index : Nat) (replacement : α) :
    ((list codec).encode (values.set index replacement)).length ≤
      ((list codec).encode values).length+(codec.encode replacement).length := by
  have bound:=sequence_set_length_le codec values index replacement
  simp only [list,List.length_set,List.length_append]
  omega
theorem array_setIfInBounds_length_le {α : Type} (codec : Codec α) (values : Array α)
    (index : Nat) (replacement : α) :
    ((array codec).encode (values.setIfInBounds index replacement)).length ≤
      ((array codec).encode values).length+(codec.encode replacement).length := by
  simpa only [array,transport,Array.toList_setIfInBounds] using
    list_set_length_le codec values.toList index replacement
theorem naturalArray_setIfInBounds_length (values : Array Nat) (index replacement : Nat) :
    ((array natural).encode (values.setIfInBounds index replacement)).length ≤
      ((array natural).encode values).length+2*replacement.size+1 := by
  simpa only [natural_length,Nat.add_assoc] using array_setIfInBounds_length_le natural values index replacement
theorem array_updates_length_le {α : Type} (codec : Codec α) (values : Array α)
    (updates : List (Nat×α)) :
    ((array codec).encode (updates.foldl (fun state update=>state.setIfInBounds update.1 update.2) values)).length ≤
      ((array codec).encode values).length+(updates.map (fun update=>(codec.encode update.2).length)).sum := by
  induction updates generalizing values with
  | nil=>simp
  | cons update rest ih=>
    have one:=array_setIfInBounds_length_le codec values update.1 update.2
    have more:=ih (values.setIfInBounds update.1 update.2)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    omega
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
theorem chosen_potential (node : Executable.Node) (anchor : Nat) (weights : Array Nat)
    (index : Nat) (values : List Nat) :
    ((Encoding.array Encoding.natural).encode (chosenWeights node anchor weights index values)).length+
      (Encoding.sequence Encoding.natural (chosenValues node anchor values)).length ≤
    ((Encoding.array Encoding.natural).encode weights).length+
      (Encoding.sequence Encoding.natural values).length := by
  by_cases selected : node.level=anchor
  · cases values with
    | nil => simp [chosenWeights,chosenValues,selected,availableWeights,availableValues]
    | cons value values =>
      have updated := Encoding.array_setIfInBounds_length_le Encoding.natural weights index value
      simp only [chosenWeights,chosenValues,selected,if_true,availableWeights,availableValues,
        Encoding.sequence,List.length_append]
      omega
  · simp [chosenWeights,chosenValues,selected]
@[simp] theorem chosenWeights_size (node : Executable.Node) (anchor : Nat)
    (weights : Array Nat) (index : Nat) (values : List Nat) :
    (chosenWeights node anchor weights index values).size=weights.size := by
  by_cases selected : node.level=anchor
  · cases values <;> simp [chosenWeights,selected,availableWeights]
  · simp [chosenWeights,selected]
def remainingValues (anchor : Nat) : List Executable.Node → List Nat → List Nat
  | [],values => values
  | node::nodes,values => remainingValues anchor nodes (chosenValues node anchor values)
theorem assignScan_cons (node : Executable.Node) (nodes : List Executable.Node) (anchor start : Nat)
    (values : List Nat) (weights : Array Nat) :
    assignScan anchor start (node::nodes) values weights=
      assignScan anchor (start+1) nodes (chosenValues node anchor values)
        (chosenWeights node anchor weights start values) := by
  by_cases selected : node.level=anchor <;> cases values <;>
    simp [assignScan,chosenValues,chosenWeights,availableValues,availableWeights,selected]
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev prepareNodeIndex : Routine 38 := sequence (ofProgram (ListPrograms.copyProgram 37 18 31 4))
  (sequence (pushBit 31 true)
    (sequence (ofProgram (ListPrograms.copyProgram 37 31 26 4))
      (ofProgram (Unary.toBinaryProgram 37 26 25 4))))
theorem prepareNodeIndex_executes (store : Store 38) (index : Nat)
    (counter : store 18=List.replicate index true)
    (e4 : store 4=[]) (e25 : store 25=[]) (e26 : store 26=[]) (e31 : store 31=[]) :
    ∃ time ≤ 30*(index+1)^2,
      Executes prepareNodeIndex store time
        (Function.update (Function.update store 31 (List.replicate (index+1) true)) 25 (index+1).bits) := by
  have a := copy_executes 37 (18:Fin 40) 31 4 (by decide) (by decide) (by decide) store e4
  rw [counter,e31,List.append_nil,List.length_replicate] at a
  let copied := Function.update store 31 (List.replicate index true)
  have b := pushBit_executes (31:Fin 40) true copied
  have prepared : Function.update copied 31 (true::copied 31)=
      Function.update store 31 (List.replicate (index+1) true) := by simp [copied,List.replicate_succ]
  rw [prepared] at b
  let unary := Function.update store 31 (List.replicate (index+1) true)
  have c := copy_executes 37 (31:Fin 40) 26 4 (by decide) (by decide) (by decide) unary (by simp [unary,e4])
  have unaryAt : unary 31=List.replicate (index+1) true := by simp [unary]
  have emptyAt : unary 26=[] := by simp [unary,e26]
  rw [unaryAt,emptyAt,List.append_nil,List.length_replicate] at c
  let doubled := Function.update unary 26 (List.replicate (index+1) true)
  obtain ⟨time,bounded,d⟩ := toBinary_executes 37 (26:Fin 40) 25 4
    (by decide) (by decide) (by decide) doubled 0 (by simp [doubled,unary,e25]) (by simp [doubled,unary,e4])
  have counterAt : doubled 26=List.replicate (index+1) true := by simp [doubled]
  rw [counterAt,List.length_replicate,Nat.zero_add] at d bounded
  have result : Function.update (Function.update doubled 26 []) 25 (index+1).bits=
      Function.update unary 25 (index+1).bits := by
    simp only [doubled,Function.update_idem]
    rw [←emptyAt,Function.update_eq_self]
  rw [result] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  nlinarith
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def preservingSumRoles {extra : Nat} (roles : Fin 5 ↪ Fin (extra+5)) : Fin 4 ↪ Fin (extra+5) where
  toFun i:=roles (![0,2,3,4] i)
  inj':=by
    intro a b same
    have selected:=roles.injective same
    fin_cases a <;> fin_cases b <;> simp_all
def preservingSum (extra : Nat) (roles : Fin 5 ↪ Fin (extra+5)) : Routine (extra+3):=
  sequence (ofProgram (ListPrograms.copyProgram (extra+2) (roles 1) (roles 2) (roles 4)))
    (accumulateAt (preservingSumRoles roles))
theorem preservingSum_executes (extra : Nat) (roles : Fin 5 ↪ Fin (extra+5))
    (store : Store (extra+3)) (e2 : store (roles 2)=[]) (e3 : store (roles 3)=[]) (e4 : store (roles 4)=[]) :
    ∃ time ≤ 30*((store (roles 0)).length+(store (roles 1)).length+1),
      Executes (preservingSum extra roles) store time
        (Function.update store (roles 0)
          (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits):=by
  have ne (i j : Fin 5) (different : i≠j) : roles i≠roles j:=fun same=>different (roles.injective same)
  have copying:=copy_executes (extra+2) (roles 1) (roles 2) (roles 4)
    (ne 1 2 (by decide)) (ne 1 4 (by decide)) (ne 2 4 (by decide)) store e4
  rw [e2,List.append_nil] at copying
  let copied:=Function.update store (roles 2) (store (roles 1))
  obtain ⟨addTime,addBound,adding⟩:=accumulateAt_executes (preservingSumRoles roles) copied
    (by simp [preservingSumRoles,copied,roles.injective.eq_iff,e3])
    (by simp [preservingSumRoles,copied,roles.injective.eq_iff,e4])
  have first : copied (preservingSumRoles roles 0)=store (roles 0):=by
    simp [preservingSumRoles,copied,roles.injective.eq_iff]
  have second : copied (preservingSumRoles roles 1)=store (roles 1):=by simp [preservingSumRoles,copied]
  rw [first,second] at addBound adding
  change Executes (accumulateAt (preservingSumRoles roles)) copied addTime
    (Function.update (Function.update copied (roles 0)
      (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits) (roles 2) []) at adding
  have final : Function.update (Function.update copied (roles 0)
      (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits) (roles 2) []=
      Function.update store (roles 0)
        (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits:=by
    funext r
    by_cases r0 : r=roles 0 <;> by_cases r2 : r=roles 2 <;>
      simp [copied,r0,r2,roles.injective.eq_iff,e2]
  rw [final] at adding
  exact ⟨_,by omega,copying.sequence adding⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def selectedFirstRoles : Fin 6 ↪ Fin 10:=⟨![0,1,6,7,8,9],by decide⟩
def selectedSecondRoles : Fin 6 ↪ Fin 10:=⟨![2,3,6,7,8,9],by decide⟩
def selectedSumRoles : Fin 5 ↪ Fin 10:=⟨![5,4,7,8,9],by decide⟩
def selectedSum : Routine 8:=sequence (Compare.preservingEquality 4 selectedFirstRoles)
  (sequence (Compare.preservingEquality 4 selectedSecondRoles)
    (sequence (ofProgram (combineFlagsProgram 8 6))
      (branchRoutine 6 (preservingSum 5 selectedSumRoles) (skip 8))))
def selectedSumCondition (store : Store 8) : Bool:=
  decide (store 0=store 1) && decide (store 2=store 3)
theorem selectedSum_executes (store : Store 8)
    (empty : ∀ r : Fin 10,6 ≤ r.val → store r=[]) :
    ∃ time ≤ 60*((store 0).length+(store 1).length+(store 2).length+(store 3).length+
        (store 4).length+(store 5).length+1),
      Executes selectedSum store time
        (if selectedSumCondition store then Function.update store 5
          (Encoding.value (store 5)+Encoding.value (store 4)).bits else store):=by
  let first:=decide (store 0=store 1)
  let second:=decide (store 2=store 3)
  have firstRun:=Compare.preservingEquality_executes 4 selectedFirstRoles store
    (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
  change Executes (Compare.preservingEquality 4 selectedFirstRoles) store
    (Compare.preservingCost (store 0) (store 1)) (Function.update store 6 (first::store 6)) at firstRun
  rw [empty 6 (by decide)] at firstRun
  let firstStore:=Function.update store 6 [first]
  have secondRun:=Compare.preservingEquality_executes 4 selectedSecondRoles firstStore
    (by simp [selectedSecondRoles,firstStore,empty])
    (by simp [selectedSecondRoles,firstStore,empty])
    (by simp [selectedSecondRoles,firstStore,empty])
  change Executes (Compare.preservingEquality 4 selectedSecondRoles) firstStore
    (Compare.preservingCost (firstStore 2) (firstStore 3))
      (Function.update firstStore 6 (decide (firstStore 2=firstStore 3)::firstStore 6)) at secondRun
  have secondResult : Function.update firstStore 6 (decide (firstStore 2=firstStore 3)::firstStore 6)=
      Function.update store 6 [second,first]:=by simp [firstStore,second]
  rw [secondResult] at secondRun
  have secondLeft : firstStore 2=store 2:=by simp [firstStore]
  have secondRight : firstStore 3=store 3:=by simp [firstStore]
  rw [secondLeft,secondRight] at secondRun
  let bothStore:=Function.update store 6 [second,first]
  have combining:=combineFlags_executes 8 6 bothStore first second [] (by simp [bothStore])
  have combinedStore : Function.update bothStore 6 [first&&second]=Function.update store 6 [first&&second]:=by
    simp [bothStore]
  rw [combinedStore] at combining
  let checked:=Function.update store 6 [first&&second]
  have restored : Function.update checked 6 []=store:=by
    simp only [checked,Function.update_idem,←empty 6 (by decide),Function.update_eq_self]
  have firstCost:=Compare.preservingCost_le (store 0) (store 1)
  have secondCost:=Compare.preservingCost_le (store 2) (store 3)
  by_cases selected : (first&&second)=true
  · obtain ⟨sumTime,sumBound,summing⟩:=preservingSum_executes 5 selectedSumRoles store
      (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
    change sumTime ≤ 30*((store 5).length+(store 4).length+1) at sumBound
    change Executes (preservingSum 5 selectedSumRoles) store sumTime
      (Function.update store 5 (Encoding.value (store 5)+Encoding.value (store 4)).bits) at summing
    have branched:=branch_executes_true (6:Fin 10) (preservingSum 5 selectedSumRoles) (skip 8) checked
      _ [] sumTime (by simp [checked,selected]) (by rw [restored];exact summing)
    have condition : selectedSumCondition store=true:=selected
    rw [condition]
    exact ⟨_,by omega,firstRun.sequence (secondRun.sequence (combining.sequence branched))⟩
  · have condition : (first&&second)=false:=Bool.eq_false_iff.mpr selected
    have branched:=branch_executes_false (6:Fin 10) (preservingSum 5 selectedSumRoles) (skip 8) checked
      store [] 0 (by simp [checked,condition]) (by rw [restored];exact Routine.skip_executes store)
    have failed : selectedSumCondition store=false:=condition
    rw [failed]
    exact ⟨_,by omega,firstRun.sequence (secondRun.sequence (combining.sequence branched))⟩
theorem selectedSumCondition_naturals (store : Store 8) (level target parent old : Nat)
    (a : store 0=level.bits) (b : store 1=target.bits) (c : store 2=parent.bits) (d : store 3=old.bits) :
    selectedSumCondition store=decide (level=target ∧ parent=old):=by
  apply Bool.eq_iff_iff.mpr
  simp only [selectedSumCondition,a,b,c,d,Encoding.bits_injective.eq_iff,Bool.and_eq_true,decide_eq_true_eq]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def childHeaderRoles : Fin 20 ↪ Fin 27 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 27=>r.val) same
def childHeader : Routine 25:=mapRegisters childHeaderRoles DagValidation.selectedHeader
def childHeaderStore (store : Store 25) (node : Executable.Node) : Store 25:=
  fun r=>if r=19 then DagValidation.nodeSuffix node else if r=0 then node.level.bits
    else if r=2 then (DagValidation.parentCode node).bits else if r=3 then [node.leader] else store r
theorem childHeader_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) :
    ∃ time ≤ 7000*((store 17).length+1)^4,
      Executes childHeader store time (childHeaderStore store nodes[index]):=by
  let original : Store 18:=store ∘ childHeaderRoles
  have originalWork (r : Fin 17) (different : r≠1) : original (DagParser.nodeRoles r)=[]:=by
    apply work (childHeaderRoles (DagParser.nodeRoles r)) (by exact r.isLt)
    intro same
    apply different
    apply Fin.ext
    simpa [childHeaderRoles,DagParser.nodeRoles] using congrArg (fun r:Fin 27=>r.val) same
  obtain ⟨time,bound,ran⟩:=DagValidation.selectedHeader_get original accepted tail status originalWork e19
    nodes index suffix input counter
  have relocated : Executes childHeader store time (childHeaderStore store nodes[index]):=by
    apply relocate_executes_frame DagValidation.selectedHeader childHeaderRoles store _ original
      (DagValidation.selectedHeaderStore original nodes[index]) time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [childHeaderStore,DagValidation.selectedHeaderStore,original,childHeaderRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n2 : r≠2:=by intro same;subst r;exact outside 2 rfl
      have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
      have n19 : r≠19:=by intro same;subst r;exact outside 19 rfl
      simp [childHeaderStore,n0,n2,n3,n19]
  change time≤(2*(store 18).length+3)*2029*((store 17).length+1)^3+
    6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode nodes[index]).length+36 at bound
  rw [counter] at bound
  have entryCount:=DagValidation.node_sequence_count_le nodes
  have entryLength:=DagValidation.node_sequence_member_le nodes nodes[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [input,List.length_append];have:=index.isLt;omega
  have nodeBound : (Encoding.node.encode nodes[index]).length≤(store 17).length:=by rw [input,List.length_append];omega
  let S:=(store 17).length+1
  have factor : 2*index.val+3≤3*S:=by dsimp only [S];omega
  have leading : (2*index.val+3)*2029*((store 17).length+1)^3≤6087*S^4:=by
    calc
      _ ≤ (3*S)*2029*S^3:=by gcongr
      _ = _:=by ring
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  refine ⟨time,?_,relocated⟩
  change time≤7000*S^4
  dsimp only [S] at leading linear ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def childSelectedRoles : Fin 10 ↪ Fin 27:=⟨![0,22,2,25,24,21,26,4,5,6],by decide⟩
def childFieldsSum : Routine 25:=mapRegisters childSelectedRoles selectedSum
def childContribution (node : Executable.Node) (target old value : Nat) : Nat:=
  if node.level=target ∧ node.parent=some old then value else 0
theorem parentCode_succ_iff (node : Executable.Node) (old : Nat) :
    DagValidation.parentCode node=old+1 ↔ node.parent=some old:=by
  cases parent:node.parent <;> simp [DagValidation.parentCode,parent]
theorem childFieldsSum_executes (store : Store 25) (node : Executable.Node)
    (target old value total : Nat)
    (level : store 0=node.level.bits) (parent : store 2=(DagValidation.parentCode node).bits)
    (targetInput : store 22=target.bits) (oldInput : store 25=(old+1).bits)
    (weight : store 24=value.bits) (accumulator : store 21=total.bits)
    (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e26 : store 26=[]) :
    ∃ time ≤ 60*(node.level.size+target.size+(DagValidation.parentCode node).size+(old+1).size+
        value.size+total.size+1),
      Executes childFieldsSum store time
        (Function.update store 21 (total+childContribution node target old value).bits):=by
  let original : Store 8:=store ∘ childSelectedRoles
  have empty (r : Fin 10) (large : 6 ≤ r.val) : original r=[]:=by
    fin_cases r
    all_goals try norm_num at large
    all_goals simp [original,childSelectedRoles,e4,e5,e6,e26]
  obtain ⟨time,bound,ran⟩:=selectedSum_executes original empty
  have first : original 0=node.level.bits:=by simp [original,childSelectedRoles,level]
  have second : original 1=target.bits:=by simp [original,childSelectedRoles,targetInput]
  have third : original 2=(DagValidation.parentCode node).bits:=by simp [original,childSelectedRoles,parent]
  have fourth : original 3=(old+1).bits:=by simp [original,childSelectedRoles,oldInput]
  have fifth : original 4=value.bits:=by simp [original,childSelectedRoles,weight]
  have sixth : original 5=total.bits:=by simp [original,childSelectedRoles,accumulator]
  rw [first,second,third,fourth,fifth,sixth] at bound
  simp only [Encoding.bits_length] at bound
  have condition:=selectedSumCondition_naturals original node.level target (DagValidation.parentCode node)
    (old+1) first second third fourth
  simp only [parentCode_succ_iff] at condition
  rw [condition,fifth,sixth,Encoding.value_bits,Encoding.value_bits] at ran
  have final : (if decide (node.level=target ∧ node.parent=some old) then
      Function.update original 5 (total+value).bits else original)=
      Function.update original 5 (total+childContribution node target old value).bits:=by
    by_cases selected : node.level=target ∧ node.parent=some old
    · simp [selected,childContribution]
    · simp [selected,childContribution,←sixth]
  rw [final] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame selectedSum childSelectedRoles store _ original
    (Function.update original 5 (total+childContribution node target old value).bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,childSelectedRoles]
  · intro r outside
    have n21 : r≠21:=by intro same;subst r;exact outside 5 rfl
    simp [n21]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def preservedPass (body : Routine 34) : Routine 34:=
  sequence (ofProgram (ListPrograms.copyProgram 33 34 17 33))
    (sequence (ofProgram (ListPrograms.copyProgram 33 35 20 33))
      (sequence body (sequence (clear 17) (clear 20))))
def preparedPassStore (store : Store 34) : Store 34:=
  Function.update (Function.update store 17 (store 34)) 20 (store 35)
def finishedPassStore (result : Store 34) : Store 34:=
  Function.update (Function.update result 17 []) 20 []
theorem preservedPass_executes (body : Routine 34) (store result : Store 34) (time : Nat)
    (e17 : store 17=[]) (e20 : store 20=[]) (e33 : store 33=[])
    (bodyRun : Executes body (preparedPassStore store) time result) :
    Executes (preservedPass body) store
      (time+5*((store 34).length+(store 35).length)+(result 17).length+(result 20).length+10)
      (finishedPassStore result):=by
  have first:=copy_executes 33 34 17 33 (by decide) (by decide) (by decide) store e33
  rw [e17,List.append_nil] at first
  let copied:=Function.update store 17 (store 34)
  have second:=copy_executes 33 35 20 33 (by decide) (by decide) (by decide) copied
    (by simp [copied,e33])
  have source : copied 35=store 35:=by simp [copied]
  have destination : copied 20=[]:=by simp [copied,e20]
  rw [source,destination,List.append_nil] at second
  have clearNodes:=clear_executes (17:Fin 36) result
  let noNodes:=Function.update result 17 []
  have clearWeights:=clear_executes (20:Fin 36) noNodes
  have remaining : noNodes 20=result 20:=by simp [noNodes]
  rw [remaining] at clearWeights
  have completed:=first.sequence (second.sequence (bodyRun.sequence (clearNodes.sequence clearWeights)))
  convert completed using 1 <;> first | rfl | omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def weightedProductRoles : Fin 13 ↪ Fin 14 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 14=>r.val) same
def weightedSumRoles : Fin 4 ↪ Fin 14:=⟨![13,2,3,4],by decide⟩
def weightedAccumulate : Routine 12:=sequence (mapRegisters weightedProductRoles NaturalCall.multiplicationRoutine)
  (accumulateAt weightedSumRoles)
theorem weightedAccumulate_executes (store : Store 12)
    (empty : ∀ r : Fin 14,2 ≤ r.val → r.val<13 → store r=[]) :
    ∃ time ≤ 83000*((store 0).length+(store 1).length+(store 13).length+1)^3,
      Executes weightedAccumulate store time
        (Function.update store 13
          (Encoding.value (store 13)+Encoding.value (store 0)*Encoding.value (store 1)).bits):=by
  obtain ⟨productTime,productBound,productRun⟩:=NaturalCall.multiplication_executes (store 0) (store 1)
  let product:=(Encoding.value (store 0)*Encoding.value (store 1)).bits
  let multiplied:=Function.update store 2 product
  have multiplying : Executes (mapRegisters weightedProductRoles NaturalCall.multiplicationRoutine)
      store productTime multiplied:=by
    apply relocate_executes_frame NaturalCall.multiplicationRoutine weightedProductRoles store multiplied
      (NaturalCall.file (store 0) (store 1) [] [] [] [] [])
      (NaturalCall.file (store 0) (store 1) product [] [] [] []) productTime _ _ _ productRun
    · funext r
      fin_cases r <;> simp [NaturalCall.file,weightedProductRoles,empty]
    · intro r
      fin_cases r <;> simp [NaturalCall.file,weightedProductRoles,multiplied,empty]
    · intro r outside
      have n2 : r≠2:=by intro same;subst r;exact outside 2 rfl
      simp [multiplied,n2]
  obtain ⟨sumTime,sumBound,summing⟩:=accumulateAt_executes weightedSumRoles multiplied
    (by simp [weightedSumRoles,multiplied,empty]) (by simp [weightedSumRoles,multiplied,empty])
  have left : multiplied (weightedSumRoles 0)=store 13:=by simp [multiplied,weightedSumRoles]
  have right : multiplied (weightedSumRoles 1)=product:=by simp [multiplied,weightedSumRoles]
  rw [left,right] at sumBound summing
  change Executes (accumulateAt weightedSumRoles) multiplied sumTime
    (Function.update (Function.update multiplied 13
      (Encoding.value (store 13)+Encoding.value product).bits) 2 []) at summing
  have productValue : Encoding.value product=Encoding.value (store 0)*Encoding.value (store 1):=
    Encoding.value_bits _
  rw [productValue] at summing
  have final : Function.update (Function.update multiplied 13
      (Encoding.value (store 13)+Encoding.value (store 0)*Encoding.value (store 1)).bits) 2 []=
      Function.update store 13
        (Encoding.value (store 13)+Encoding.value (store 0)*Encoding.value (store 1)).bits:=by
    funext r
    by_cases r2 : r=2 <;> by_cases r13 : r=13 <;> simp [multiplied,r2,r13,empty]
  rw [final] at summing
  have productLength:=NaturalCall.product_bits_length (store 0) (store 1)
  change product.length ≤ (store 0).length+(store 1).length at productLength
  let S:=(store 0).length+(store 1).length+(store 13).length+1
  have productLimit : productTime ≤ 82000*S^3:=by
    apply productBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3)
  have linear : S ≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 83000*S^3;dsimp only [S] at productLimit linear one ⊢;omega,
    multiplying.sequence summing⟩
def weightedAccumulateAt {registers : Nat} (roles : Fin 14 ↪ Fin (registers+2)) : Routine registers:=
  mapRegisters roles weightedAccumulate
theorem weightedAccumulateAt_executes {registers : Nat} (roles : Fin 14 ↪ Fin (registers+2))
    (store : Store registers) (empty : ∀ r : Fin 14,2 ≤ r.val → r.val<13 → store (roles r)=[]) :
    ∃ time ≤ 83000*((store (roles 0)).length+(store (roles 1)).length+(store (roles 13)).length+1)^3,
      Executes (weightedAccumulateAt roles) store time
        (Function.update store (roles 13)
          (Encoding.value (store (roles 13))+Encoding.value (store (roles 0))*Encoding.value (store (roles 1))).bits):=by
  obtain ⟨time,bound,run⟩:=weightedAccumulate_executes (store ∘ roles) empty
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame weightedAccumulate roles store _ (store ∘ roles)
    (Function.update (store ∘ roles) 13
      (Encoding.value (store (roles 13))+Encoding.value (store (roles 0))*Encoding.value (store (roles 1))).bits)
    time rfl _ _ run
  · intro r
    simp [Function.update,roles.injective.eq_iff]
  · intro r outside
    have other : r≠roles 13:=fun equal=>outside 13 equal.symm
    simp [other]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def selectedProductRoles : Fin 14 ↪ Fin 22 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 22=>r.val) same
def selectedProductFirst : Fin 6 ↪ Fin 22:=⟨![14,15,18,19,20,21],by decide⟩
def selectedProductSecond : Fin 6 ↪ Fin 22:=⟨![16,17,18,19,20,21],by decide⟩
def selectedProduct : Routine 20:=sequence (Compare.preservingEquality 16 selectedProductFirst)
  (sequence (Compare.preservingEquality 16 selectedProductSecond)
    (sequence (ofProgram (combineFlagsProgram 20 18))
      (branchRoutine 18 (weightedAccumulateAt selectedProductRoles) (skip 20))))
def selectedProductCondition (store : Store 20) : Bool:=
  decide (store 14=store 15) && decide (store 16=store 17)
theorem selectedProduct_executes (store : Store 20)
    (empty : ∀ r : Fin 22,(2 ≤ r.val ∧ r.val<13) ∨ 18 ≤ r.val → store r=[]) :
    ∃ time ≤ 84000*((store 0).length+(store 1).length+(store 13).length+(store 14).length+
        (store 15).length+(store 16).length+(store 17).length+1)^3,
      Executes selectedProduct store time
        (if selectedProductCondition store then Function.update store 13
          (Encoding.value (store 13)+Encoding.value (store 0)*Encoding.value (store 1)).bits else store):=by
  let first:=decide (store 14=store 15)
  let second:=decide (store 16=store 17)
  have firstRun:=Compare.preservingEquality_executes 16 selectedProductFirst store
    (empty 19 (by decide)) (empty 20 (by decide)) (empty 21 (by decide))
  change Executes (Compare.preservingEquality 16 selectedProductFirst) store
    (Compare.preservingCost (store 14) (store 15)) (Function.update store 18 (first::store 18)) at firstRun
  rw [empty 18 (by decide)] at firstRun
  let firstStore:=Function.update store 18 [first]
  have secondRun:=Compare.preservingEquality_executes 16 selectedProductSecond firstStore
    (by simp [selectedProductSecond,firstStore,empty])
    (by simp [selectedProductSecond,firstStore,empty])
    (by simp [selectedProductSecond,firstStore,empty])
  change Executes (Compare.preservingEquality 16 selectedProductSecond) firstStore
    (Compare.preservingCost (firstStore 16) (firstStore 17))
      (Function.update firstStore 18 (decide (firstStore 16=firstStore 17)::firstStore 18)) at secondRun
  have secondResult : Function.update firstStore 18 (decide (firstStore 16=firstStore 17)::firstStore 18)=
      Function.update store 18 [second,first]:=by simp [firstStore,second]
  rw [secondResult] at secondRun
  have secondLeft : firstStore 16=store 16:=by simp [firstStore]
  have secondRight : firstStore 17=store 17:=by simp [firstStore]
  rw [secondLeft,secondRight] at secondRun
  let bothStore:=Function.update store 18 [second,first]
  have combining:=combineFlags_executes 20 18 bothStore first second [] (by simp [bothStore])
  have combinedStore : Function.update bothStore 18 [first&&second]=Function.update store 18 [first&&second]:=by
    simp [bothStore]
  rw [combinedStore] at combining
  let checked:=Function.update store 18 [first&&second]
  have restored : Function.update checked 18 []=store:=by
    simp only [checked,Function.update_idem,←empty 18 (by decide),Function.update_eq_self]
  have firstCost:=Compare.preservingCost_le (store 14) (store 15)
  have secondCost:=Compare.preservingCost_le (store 16) (store 17)
  let S:=(store 0).length+(store 1).length+(store 13).length+(store 14).length+
    (store 15).length+(store 16).length+(store 17).length+1
  have linear : S ≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  by_cases selected : (first&&second)=true
  · have workspace (r : Fin 14) (lo : 2 ≤ r.val) (hi : r.val<13) : store (selectedProductRoles r)=[]:=
      empty (selectedProductRoles r) (Or.inl ⟨lo,hi⟩)
    obtain ⟨bodyTime,bodyBound,bodyRun⟩:=weightedAccumulateAt_executes selectedProductRoles store workspace
    change bodyTime ≤ 83000*((store 0).length+(store 1).length+(store 13).length+1)^3 at bodyBound
    change Executes (weightedAccumulateAt selectedProductRoles) store bodyTime
      (Function.update store 13
        (Encoding.value (store 13)+Encoding.value (store 0)*Encoding.value (store 1)).bits) at bodyRun
    have branched:=branch_executes_true (18:Fin 22) (weightedAccumulateAt selectedProductRoles) (skip 20) checked
      _ [] bodyTime (by simp [checked,selected]) (by rw [restored];exact bodyRun)
    have condition : selectedProductCondition store=true:=selected
    rw [condition]
    have bodyLimit : bodyTime ≤ 83000*S^3:=by
      apply bodyBound.trans
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3)
    refine ⟨_,?_,firstRun.sequence (secondRun.sequence (combining.sequence branched))⟩
    change _ ≤ 84000*S^3
    dsimp only [S] at bodyLimit linear one ⊢
    omega
  · have condition : (first&&second)=false:=Bool.eq_false_iff.mpr selected
    have branched:=branch_executes_false (18:Fin 22) (weightedAccumulateAt selectedProductRoles) (skip 20) checked
      store [] 0 (by simp [checked,condition]) (by rw [restored];exact Routine.skip_executes store)
    have failed : selectedProductCondition store=false:=condition
    rw [failed]
    refine ⟨_,?_,firstRun.sequence (secondRun.sequence (combining.sequence branched))⟩
    change _ ≤ 84000*S^3
    dsimp only [S] at linear one ⊢
    omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def weightLookup (extra : Nat) (roles : Fin 8 ↪ Fin (extra+8)) : Routine (extra+6) :=
  sequence (pushBit (roles 1) true)
    (sequence (FieldAccess.preservingRead extra roles)
      (sequence (discardBit (roles 1)) (discardBit (roles 3))))
theorem weightLookup_executes (extra : Nat) (roles : Fin 8 ↪ Fin (extra+8))
    (store : Store (extra+6)) (values : List Nat)
    (input : store (roles 0)=(Encoding.list Encoding.natural).encode values)
    (e4 : store (roles 4)=[]) (e5 : store (roles 5)=[]) (e6 : store (roles 6)=[]) (e7 : store (roles 7)=[]) :
    ∃ time ≤ 10*(store (roles 0)).length+8*(store (roles 1)).length+28,
      Executes (weightLookup extra roles) store time
        (Function.update store (roles 2)
          ((values[(store (roles 1)).length]?.getD 0).bits++store (roles 2))) := by
  have different (i j : Fin 8) (ne : i≠j) : roles i≠roles j := fun same => ne (roles.injective same)
  have pushing := pushBit_executes (roles 1) true store
  let prepared := Function.update store (roles 1) (true::store (roles 1))
  obtain ⟨readTime,readBound,reading⟩ := FieldAccess.preservingRead_executes extra roles prepared
    (by simp [prepared,different 4 1 (by decide),e4])
    (by simp [prepared,different 5 1 (by decide),e5])
    (by simp [prepared,different 6 1 (by decide),e6])
    (by simp [prepared,different 7 1 (by decide),e7])
  have source : prepared (roles 0)=store (roles 0) := by simp [prepared,different 0 1 (by decide)]
  have index : prepared (roles 1)=true::store (roles 1) := by simp [prepared]
  have payload : prepared (roles 2)=store (roles 2) := by simp [prepared,different 2 1 (by decide)]
  have flag : prepared (roles 3)=store (roles 3) := by simp [prepared,different 3 1 (by decide)]
  rw [source,index] at reading readBound
  rw [payload,flag] at reading
  simp only [List.length_cons] at reading readBound
  have selected := FieldAccess.selectPayload_naturalList values (store (roles 1)).length
  rw [input,selected] at reading
  have bits : ((values[(store (roles 1)).length]?).map Nat.bits).getD []=
      ((values[(store (roles 1)).length]?).getD 0).bits := by
    cases found : values[(store (roles 1)).length]? <;> simp [Nat.zero_bits]
  rw [bits] at reading
  let resultBits := (values[(store (roles 1)).length]?.getD 0).bits
  let found := (values[(store (roles 1)).length]?).isSome
  have presence : ((values[(store (roles 1)).length]?).map Nat.bits).isSome=found := by
    simp [found]
  rw [presence] at reading
  let read := Function.update (Function.update prepared (roles 2) (resultBits++store (roles 2)))
    (roles 3) (found::store (roles 3))
  have discardIndex := discardBit_executes (roles 1) read
  have readIndex : read (roles 1)=true::store (roles 1) := by
    simp [read,prepared,different 1 2 (by decide),different 1 3 (by decide)]
  rw [readIndex,List.tail_cons] at discardIndex
  let restored := Function.update read (roles 1) (store (roles 1))
  have discardFlag := discardBit_executes (roles 3) restored
  have readFlag : restored (roles 3)=found::store (roles 3) := by
    simp [restored,read,different 3 1 (by decide)]
  rw [readFlag,List.tail_cons] at discardFlag
  have final : Function.update restored (roles 3) (store (roles 3))=
      Function.update store (roles 2) (resultBits++store (roles 2)) := by
    funext r
    by_cases at1 : r=roles 1
    · subst r;simp [restored,read,prepared,different 1 2 (by decide),different 1 3 (by decide)]
    · by_cases at2 : r=roles 2
      · subst r;simp [restored,read,prepared,different 2 1 (by decide),different 2 3 (by decide)]
      · by_cases at3 : r=roles 3
        · subst r;simp [restored,read,prepared,different 3 2 (by decide)]
        · simp [restored,read,prepared,at1,at2,at3]
  rw [final] at discardFlag
  have execution := pushing.sequence (reading.sequence (discardIndex.sequence discardFlag))
  exact ⟨_,by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def prepareQuery : Routine 46 := sequence (ofProgram (ListPrograms.copyProgram 45 43 18 0))
  (sequence (ofProgram (Unary.toBinaryProgram 45 18 31 0)) (frameRoutine 45 31 33 0))
theorem prepareQuery_executes (store : Store 46)
    (e0 : store 0=[]) (e18 : store 18=[]) (e31 : store 31=[]) (e33 : store 33=[]) :
    ∃ time ≤ 20*((store 43).length+1)^2,
      Executes prepareQuery store time
        (Function.update store 33 (Encoding.natural.encode (store 43).length)) := by
  have a:=copy_executes 45 (43:Fin 48) 18 0 (by decide) (by decide) (by decide) store e0
  rw [e18,List.append_nil] at a
  let copied:=Function.update store 18 (store 43)
  obtain ⟨binaryTime,binaryBound,b⟩:=toBinary_executes 45 (18:Fin 48) 31 0
    (by decide) (by decide) (by decide) copied 0
    (by simpa [copied] using e31) (by simp [copied,e0])
  have count : copied 18=store 43 := by simp [copied]
  rw [count,Nat.zero_add] at b
  rw [count] at binaryBound
  let converted:=Function.update store 31 (store 43).length.bits
  have restored : Function.update (Function.update copied 18 []) 31 (store 43).length.bits=converted := by
    simp only [copied,Function.update_idem]
    rw [←e18,Function.update_eq_self]
  rw [restored] at b
  have c:=frame_executes_updates 45 (31:Fin 48) 33 0 (by decide) (by decide) (by decide)
    converted (by simp [converted,e0])
  have value : converted 31=(store 43).length.bits := by simp [converted]
  have output : converted 33=[] := by simp [converted,e33]
  rw [value,output,List.append_nil,Encoding.bits_length] at c
  have final : Function.update (Function.update converted 31 []) 33
      (Encoding.frame (store 43).length.bits)=
      Function.update store 33 (Encoding.natural.encode (store 43).length) := by
    simp only [converted,Function.update_idem]
    rw [←e31,Function.update_eq_self]
    rfl
  rw [final] at c
  have width : (store 43).length.size ≤ (store 43).length:=Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change 5*(store 43).length+2+1+(binaryTime+1+(5*(store 43).length.size+4)) ≤
    20*((store 43).length+1)^2
  nlinarith only [binaryBound,width]
end Counting.StackMachine.AuditDescendant
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
def subtractLength (extra : Nat) (source target counter work : Fin (extra+4)) : Routine (extra+2) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+1) source counter work))
    (ofProgram (Lookup.dropProgram (extra+2) target counter))
theorem subtractLength_executes (extra : Nat) (source target counter work : Fin (extra+4))
    (sc : source ≠ counter) (sw : source ≠ work) (cw : counter ≠ work) (tc : target ≠ counter)
    (store : Fin (extra+4) → List Bool) (counterEmpty : store counter=[]) (workEmpty : store work=[]) :
    Executes (subtractLength extra source target counter work) store (7*(store source).length+4)
      (Function.update store target ((store target).drop (store source).length)) := by
  let copied := Function.update store counter (store source)
  have copiedRun : Executes (ofProgram (ListPrograms.copyProgram (extra+1) source counter work)) store
      (5*(store source).length+2) copied := by
    simpa +instances only [ListPrograms.copyProgram,counterEmpty,List.append_nil,copied] using
      copy_executes (extra+1) source counter work sc sw cw store workEmpty
  have dropped := Lookup.drop_executes (extra+2) target counter tc copied
  have restored : Function.update copied counter [] = store := by
    simp only [copied,Function.update_idem,← counterEmpty,Function.update_eq_self]
  have counterValue : copied counter=store source := by simp [copied]
  have targetValue : copied target=store target := by simp [copied,tc]
  have droppedRun : Executes (ofProgram (Lookup.dropProgram (extra+2) target counter)) copied
      (2*(store source).length+1) (Function.update store target ((store target).drop (store source).length)) := by
    simpa +instances only [Lookup.dropProgram,restored,counterValue,targetValue] using dropped
  have combined := copiedRun.sequence droppedRun
  simpa +instances only [subtractLength,ListPrograms.copyProgram,Lookup.dropProgram,
    show 5*(store source).length+2+1+(2*(store source).length+1)=7*(store source).length+4 by omega] using combined
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.NetworkComplement
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def file (data : Fin 30 → List Bool) : Store 158 :=
  fun r => if inside : 130 ≤ r.val then data ⟨r.val-130,by omega⟩ else []
def context : Fin 30 ↪ Fin 160 where
  toFun r := ⟨130+r.val,by omega⟩
  inj' := by intro a b h;apply Fin.ext;have := congrArg Fin.val h;dsimp at this;omega
def localRoles (registers : Nat) (small : registers ≤ 128) : Fin (registers+2) ↪ Fin 160 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b h;exact Fin.ext (congrArg (fun r : Fin 160 => r.val) h)
@[simp] theorem file_context (data : Fin 30 → List Bool) (r : Fin 30) :
    file data (context r)=data r := by simp [file,context]
@[simp] theorem file_local (data : Fin 30 → List Bool) (r : Fin 160) (low : r.val<130) :
    file data r=[] := by simp [file,show ¬130≤ r.val by omega]
theorem context_ne_local (r : Fin 30) (i : Fin 160) (low : i.val<130) : context r≠i := by
  intro h
  have := congrArg Fin.val h
  change 130+r.val=i.val at this
  omega
theorem file_update (data : Fin 30 → List Bool) (r : Fin 30) (word : List Bool) :
    Function.update (file data) (context r) word=file (Function.update data r word) := by
  funext i
  by_cases inside : 130 ≤ i.val
  · by_cases same : i=context r
    · subst i;simp
    · have ne : (⟨i.val-130,by omega⟩:Fin 30)≠r := by
        intro h;apply same;apply Fin.ext
        have := congrArg Fin.val h
        change i.val-130=r.val at this
        change i.val=130+r.val
        omega
      simp [file,inside,same,ne]
  · have ne : i≠context r := (context_ne_local r i (by omega)).symm
    simp [file,inside,ne]
def call {registers : Nat} (routine : Routine registers) (small : registers≤128)
    (source target : Fin 30) : Routine 158 :=
  sequence (ofProgram (ListPrograms.copyProgram 157 (context source) 0 1))
    (sequence (relocate routine (localRoles registers small))
      (sequence (ofProgram (ListPrograms.copyProgram 157 1 (context target) 0)) (clear 1)))
theorem call_executes {registers : Nat} (routine : Routine registers) (small : registers≤128)
    (data : Fin 30→List Bool) (source target : Fin 30) (empty : data target=[])
    (output : List Bool) (time : Nat)
    (run : Executes routine (inputStore registers (data source)) time (outputStore registers output)) :
    Executes (call routine small source target) (file data)
      (5*(data source).length+6*output.length+time+8)
      (file (Function.update data target output)) := by
  have copy := copy_executes 157 (context source) 0 1
    (context_ne_local source 0 (by decide)) (context_ne_local source 1 (by decide)) (by decide)
    (file data) (by simp)
  rw [file_context,show file data 0=[] by simp,List.append_nil] at copy
  let ready := Function.update (file data) 0 (data source)
  let finished := Function.update (file data) 1 output
  have invoked : Executes (relocate routine (localRoles registers small)) ready time finished := by
    apply relocate_executes_frame routine (localRoles registers small) ready finished
      (inputStore registers (data source)) (outputStore registers output) time
    · funext r
      have low : (localRoles registers small r).val<130 := by change r.val<130;omega
      have zero : localRoles registers small r=0 ↔ r=0 := by
        simp only [Fin.ext_iff]; rfl
      simp [ready,inputStore,Function.update,zero,file_local _ _ low]
    · intro r
      have low : (localRoles registers small r).val<130 := by change r.val<130;omega
      have one : localRoles registers small r=1 ↔ r=1 := by
        simp only [Fin.ext_iff]; rfl
      simp [finished,outputStore,Function.update,one,file_local _ _ low]
    · intro r outside
      have n0 := (outside 0).symm
      have n1 := (outside 1).symm
      change r≠0 at n0
      change r≠1 at n1
      simp [finished,ready,n0,n1]
    · exact run
  have exporting := copy_executes 157 (1:Fin 160) (context target) 0
    (context_ne_local target 1 (by decide)).symm (by decide) (context_ne_local target 0 (by decide))
    finished (by simp [finished])
  rw [show finished 1=output by simp [finished],
    show finished (context target)=[] by simp [finished,(context_ne_local target 1 (by decide)),empty],
    List.append_nil] at exporting
  let exported := Function.update finished (context target) output
  have erased := clear_executes (1:Fin 160) exported
  rw [show exported 1=output by simp [exported,finished,(context_ne_local target 1 (by decide)).symm]] at erased
  have final : Function.update exported 1 []=file (Function.update data target output) := by
    rw [← file_update]
    funext r
    by_cases one : r=1
    · subst r;simp [exported,finished,(context_ne_local target 1 (by decide)).symm]
    · simp [exported,finished,Function.update,one]
  rw [final] at erased
  have composed := copy.sequence (invoked.sequence (exporting.sequence erased))
  simpa only [call,show 5*(data source).length+2+1+(time+1+(5*output.length+2+1+(output.length+1)))=5*(data source).length+6*output.length+time+8 by omega] using composed
end Counting.StackMachine.NetworkComplement
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
open EncodingPrograms
variable {registers : Nat}
def readBit (source target : Fin (registers+2)) : Routine registers :=
  branchRoutine source (pushBit target true) (pushBit target false)
theorem readBit_executes (source target : Fin (registers+2)) (different : source≠target)
    (store : Store registers) (bit : Bool) (suffix : List Bool) (input : store source=bit::suffix) :
    Executes (readBit source target) store 2
      (Function.update (Function.update store source suffix) target (bit::store target)) := by
  let consumed:=Function.update store source suffix
  have pushing:=pushBit_executes target bit consumed
  have unchanged : consumed target=store target := by simp [consumed,different.symm]
  rw [unchanged] at pushing
  cases bit
  · exact branch_executes_false source _ _ store _ suffix 1 input pushing
  · exact branch_executes_true source _ _ store _ suffix 1 input pushing
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Key
open Routine EncodingPrograms
variable {registers : Nat}
def emitLeader (source target : Fin (registers+2)) : Routine registers :=
  branchRoutine source (prepend target [true,true,false]) (prepend target [false])
theorem emitLeader_executes (source target : Fin (registers+2)) (different : source≠target)
    (store : Store registers) (leader : Bool) (input : store source=[leader]) :
    Executes (emitLeader source target) store
      (1+2*(Encoding.natural.encode (if leader then 1 else 0)).length)
      (Function.update (Function.update store source []) target
        (Encoding.natural.encode (if leader then 1 else 0)++store target)) := by
  let consumed := Function.update store source []
  have pushing := prepend_executes target (Encoding.natural.encode (if leader then 1 else 0)) consumed
  have unchanged : consumed target=store target := by simp [consumed,different.symm]
  rw [unchanged] at pushing
  cases leader
  · exact branch_executes_false source _ _ store _ [] 2 input pushing
  · exact branch_executes_true source _ _ store _ [] 6 input pushing
end Counting.StackMachine.DagUpdate.Key
end


