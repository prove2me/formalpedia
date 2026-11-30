-- Prove2me | Definitions.hex_6e.hex_14.Def_ADDN_A01_020
-- name    : ADDN_A01_020
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:28:23.07308+00:00
-- url     : https://prove2.me/theorems/6e140a16-f13c-5365-939b-ccfe30a8b1fe
-- title:
--   ADDN library part A01_020
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.RealizabilityInitialCountScan`, `Counting.RealizabilityDemandScan`, `Counting.StackRealizabilityDemandHeader`, `Counting.AuditBalanceSpec`, `Counting.AuditBalanceRoundsSpec`, `Counting.AuditBalanceSuffix`, `Counting.StackAuditDescendantCompleteInput`, `Counting.StackAuditDescendantCompleteNodes`, `Counting.StackAuditDescendantCompleteHeader`, `Counting.AuditDescendantSpec`, `Counting.StackAuditDescendantLevel`, `Counting.StackAuditAscendRead`, `Counting.StackAuditAscendParent`, `Counting.AuditAscendSpec`, `Counting.AuditDescendantRange`, `Counting.StackProtocolVistaDepth`, `Counting.StackCoreSchedule`, `Counting.StackEmitBinary`, `Counting.StackDagInternSelect`, `Counting.StackRoutineCopyReverse`, `Counting.StackDagSortSelect`, `Counting.StackRealizabilityRepeatBit` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Executable
theorem filtered_sum_scan {α : Type} (values : List α) (predicate : α → Bool) (value : α → Nat) :
    ((values.filter predicate).map value).sum=
      (values.map (fun a => if predicate a then value a else 0)).sum := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    cases accepted : predicate head <;> simp [accepted,ih]
theorem initialCount_scan (vista : Vista) (weights : Array Nat) (b : Bool) :
    initialCount vista weights b=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=0 ∧ (vista.node i).leader=b then weight weights i else 0)).sum := by
  rw [initialCount,levelNodes,filtered_sum_scan]
  congr 1
  apply List.map_congr_left
  intro i _member
  by_cases level : (vista.node i).level=0 <;>
    by_cases leader : (vista.node i).leader=b <;> simp [level,leader]
theorem childCount_scan (vista : Vista) (weights : Array Nat) (r old : Nat) :
    childCount vista weights r old=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 ∧ (vista.node i).parent=some old then weight weights i else 0)).sum := by
  rw [childCount,children,levelNodes,filtered_sum_scan,filtered_sum_scan]
  congr 1
  apply List.map_congr_left
  intro i _member
  by_cases level : (vista.node i).level=r+1 <;>
    by_cases parent : (vista.node i).parent=some old <;> simp [level,parent]
theorem supply_scan (vista : Vista) (weights : Array Nat) (r old : Nat) :
    supply vista weights r old=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 ∧ (vista.node i).parent=some old
        then weight weights i*(vista.node i).degree else 0)).sum := by
  rw [supply,children,levelNodes,filtered_sum_scan,filtered_sum_scan]
  congr 1
  apply List.map_congr_left
  intro i _member
  by_cases level : (vista.node i).level=r+1 <;>
    by_cases parent : (vista.node i).parent=some old <;> simp [level,parent]
theorem demand_scan (vista : Vista) (weights : Array Nat) (r old : Nat) :
    demand vista weights r old=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 then weight weights i*countFrom (vista.node i) old else 0)).sum := by
  rw [demand,levelNodes,filtered_sum_scan]
  simp only [beq_iff_eq]
theorem hidden_scan (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    hidden N vista weights r=N-
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 then weight weights i else 0)).sum := by
  rw [hidden,levelNodes,filtered_sum_scan]
  simp only [beq_iff_eq]
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Counting.Executable
theorem bundleCount_sum (edges : List (Nat × Nat)) (source : Nat) :
    bundleCount source edges = (edges.map (fun edge => if edge.1=source then edge.2 else 0)).sum := by
  induction edges with
  | nil => rfl
  | cons edge rest ih => simp only [bundleCount,List.map_cons,List.sum_cons,ih]
theorem countFrom_sum (node : Node) (source : Nat) (sorted : countsSorted node.incoming=true) :
    countFrom node source = (node.incoming.map (fun edge => if edge.1=source then edge.2 else 0)).sum := by
  rw [countFrom,lookup_eq_bundleCount _ (sparse_of_countsSorted _ sorted),bundleCount_sum]
theorem weighted_countFrom_sum (node : Node) (source amount : Nat) (sorted : countsSorted node.incoming=true) :
    amount*countFrom node source =
      (node.incoming.map (fun edge => if edge.1=source then amount*edge.2 else 0)).sum := by
  rw [countFrom_sum node source sorted]
  have scaled (edges : List (Nat × Nat)) :
      amount*(edges.map (fun edge => if edge.1=source then edge.2 else 0)).sum =
        (edges.map (fun edge => if edge.1=source then amount*edge.2 else 0)).sum := by
    induction edges with
    | nil => simp
    | cons edge rest ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
      by_cases same : edge.1=source <;> simp [same]
  exact scaled node.incoming
end Counting.RealizabilityVerifier
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def demandHeaderRoles : Fin 20 ↪ Fin 32 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 32=>r.val) same
def demandHeader : Routine 30:=mapRegisters demandHeaderRoles DagValidation.selectedHeader
def demandHeaderStore (store : Store 30) (node : Executable.Node) : Store 30:=
  fun r=>if r=19 then DagValidation.nodeSuffix node else if r=0 then node.level.bits
    else if r=2 then (DagValidation.parentCode node).bits else if r=3 then [node.leader] else store r
theorem demandHeader_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) :
    ∃ time ≤ 7000*((store 17).length+1)^4,
      Executes demandHeader store time (demandHeaderStore store nodes[index]):=by
  let original : Store 18:=store ∘ demandHeaderRoles
  have originalWork (r : Fin 17) (different : r≠1) : original (DagParser.nodeRoles r)=[]:=by
    apply work (demandHeaderRoles (DagParser.nodeRoles r)) (by exact r.isLt)
    intro same
    apply different
    apply Fin.ext
    simpa [demandHeaderRoles,DagParser.nodeRoles] using congrArg (fun r:Fin 32=>r.val) same
  obtain ⟨time,bound,ran⟩:=DagValidation.selectedHeader_get original accepted tail status originalWork e19
    nodes index suffix input counter
  have relocated : Executes demandHeader store time (demandHeaderStore store nodes[index]):=by
    apply relocate_executes_frame DagValidation.selectedHeader demandHeaderRoles store _ original
      (DagValidation.selectedHeaderStore original nodes[index]) time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [demandHeaderStore,DagValidation.selectedHeaderStore,original,demandHeaderRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n2 : r≠2:=by intro same;subst r;exact outside 2 rfl
      have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
      have n19 : r≠19:=by intro same;subst r;exact outside 19 rfl
      simp [demandHeaderStore,n0,n2,n3,n19]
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
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def auditBalanceAt (vista : Vista) (weights : Array Nat) (round parent : Nat) : Bool :=
  decide (RealizabilityVerifier.demand vista weights round parent=
    RealizabilityVerifier.supply vista weights round parent)
def auditBalanceLevel (vista : Vista) (weights : Array Nat) (round : Nat) : Bool :=
  (List.range vista.nodes.size).all (fun parent=>
    if (vista.node parent).level=round then auditBalanceAt vista weights round parent else true)
def auditBalance (vista : Vista) (weights : Array Nat) (anchor : Nat) : Bool :=
  (List.range anchor).all (fun r=>r==0 || auditBalanceLevel vista weights (r-1))
theorem auditBalanceLevel_eq (vista : Vista) (weights : Array Nat) (round : Nat) :
    auditBalanceLevel vista weights round=
      (levelNodes vista round).all (auditBalanceAt vista weights round) := by
  simp only [auditBalanceLevel,levelNodes,List.all_filter]
  apply congrArg (fun predicate : Nat → Bool=>(List.range vista.nodes.size).all predicate)
  funext parent
  by_cases selected : (vista.node parent).level=round <;> simp [selected]
theorem auditBalanceAt_eq (vista : Vista) (weights : Array Nat) (round parent : Nat) :
    auditBalanceAt vista weights round parent=
      (((levelNodes vista (round+1)).map (fun v=>
        countFrom (vista.node v) parent*(weights[v]?.getD 0))).sum ==
      ((children vista parent (round+1)).map (fun v=>
        (vista.node v).degree*(weights[v]?.getD 0))).sum) := by
  apply Bool.eq_iff_iff.mpr
  simp only [auditBalanceAt,RealizabilityVerifier.demand,RealizabilityVerifier.supply,
    RealizabilityVerifier.weight,Nat.mul_comm,beq_iff_eq,decide_eq_true_eq]
theorem auditBalance_eq (vista : Vista) (weights : Array Nat) (anchor : Nat) :
    auditBalance vista weights anchor=
      (List.range anchor).all (fun r=>r==0 ||
        (levelNodes vista (r-1)).all (fun parent=>
          ((levelNodes vista r).map (fun v=>
            countFrom (vista.node v) parent*(weights[v]?.getD 0))).sum ==
          ((children vista parent r).map (fun v=>
            (vista.node v).degree*(weights[v]?.getD 0))).sum)) := by
  unfold auditBalance
  apply congrArg (fun predicate : Nat → Bool=>(List.range anchor).all predicate)
  funext r
  by_cases zero : r=0
  · simp [zero]
  · rw [auditBalanceLevel_eq]
    have successor : r-1+1=r := by omega
    apply congrArg (fun predicate : Nat → Bool=>r==0 || (levelNodes vista (r-1)).all predicate)
    funext parent
    rw [auditBalanceAt_eq,successor]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def auditBalanceRounds (vista : Vista) (weights : Array Nat) (start count : Nat) : Bool :=
  (List.range' start count).all (auditBalanceLevel vista weights)
theorem auditBalanceRounds_zero (vista : Vista) (weights : Array Nat) (start : Nat) :
    auditBalanceRounds vista weights start 0=true := rfl
theorem auditBalanceRounds_succ (vista : Vista) (weights : Array Nat) (start count : Nat) :
    auditBalanceRounds vista weights start (count+1)=
      (auditBalanceLevel vista weights start && auditBalanceRounds vista weights (start+1) count) := by
  simp only [auditBalanceRounds,List.range'_succ,List.all_cons]
theorem auditBalanceRounds_anchor (vista : Vista) (weights : Array Nat) (anchor : Nat) :
    auditBalanceRounds vista weights 0 (anchor-1)=auditBalance vista weights anchor := by
  apply Bool.eq_iff_iff.mpr
  simp only [auditBalanceRounds,auditBalance,List.all_eq_true,List.mem_range'_1,List.mem_range,
    Nat.zero_le,Nat.zero_add,true_and,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro checked r inside
    by_cases zero : r=0
    · exact Or.inl zero
    · exact Or.inr (checked (r-1) (by omega))
  · intro checked r inside
    have atNext := checked (r+1) (by omega)
    simpa using atNext
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem failed_balance_rejects (vista : Vista) (candidate last anchor : Nat)
    (values : Array Rat) (natural : Array Nat)
    (converted : positiveNaturals? values=some natural)
    (failure : auditBalance vista (propagateWeights vista anchor natural) anchor=false) :
    auditSuffix? vista candidate last anchor (some values)=none := by
  simp [auditSuffix?,converted,←auditBalance_eq,failure]
end Counting.Executable
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
def completeInputWord (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) : List Bool :=
  Encoding.natural.encode anchor++Encoding.natural.encode last++Encoding.frame (Encoding.vista.encode vista)++
    (Encoding.array Encoding.natural).encode weights
def completeInputFile (source anchor last code weights : List Bool) : Store 46 := fun r=>
  if r=0 then source else if r=40 then anchor else if r=34 then last else if r=17 then code
  else if r=32 then weights else []
abbrev readCompleteInput : Routine 46 := sequence (ofProgram (unframeProgram 45 0 40 47))
  (sequence (ofProgram (unframeProgram 45 0 34 47))
    (sequence (ofProgram (unframeProgram 45 0 17 47)) (move 45 0 32 47)))
theorem completeInputWord_length (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) :
    (completeInputWord vista weights anchor last).length=
      2*anchor.size+1+(2*last.size+1)+(2*(Encoding.vista.encode vista).length+1)+
        ((Encoding.array Encoding.natural).encode weights).length := by
  simp [completeInputWord,List.length_append,Encoding.natural_length,Encoding.frame_length,Nat.add_assoc]
theorem readCompleteInput_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) :
    ∃ time ≤ 100*((completeInputWord vista weights anchor last).length+1)^2,
      Executes readCompleteInput (inputStore 46 (completeInputWord vista weights anchor last)) time
        (completeInputFile [] anchor.bits last.bits (Encoding.vista.encode vista)
          ((Encoding.array Encoding.natural).encode weights)) := by
  let code:=Encoding.vista.encode vista
  let values:=(Encoding.array Encoding.natural).encode weights
  let initial:=completeInputFile (completeInputWord vista weights anchor last) [] [] [] []
  let first:=completeInputFile (Encoding.natural.encode last++Encoding.frame code++values) anchor.bits [] [] []
  have a:=unframe_canonical_executes 45 (0:Fin 48) 40 47 (by decide) (by decide) (by decide)
    initial anchor.bits (Encoding.natural.encode last++Encoding.frame code++values)
    (by simp [initial,completeInputFile,completeInputWord,Encoding.natural,List.append_assoc,code,values]) rfl
  have firstStore : Function.update (Function.update initial 0
      (Encoding.natural.encode last++Encoding.frame code++values)) 40 (anchor.bits++initial 40)=first := by
    funext r;fin_cases r <;> simp [initial,first,completeInputFile]
  rw [firstStore] at a
  let second:=completeInputFile (Encoding.frame code++values) anchor.bits last.bits [] []
  have b:=unframe_canonical_executes 45 (0:Fin 48) 34 47 (by decide) (by decide) (by decide)
    first last.bits (Encoding.frame code++values)
    (by simp [first,completeInputFile,Encoding.natural,List.append_assoc]) rfl
  have secondStore : Function.update (Function.update first 0 (Encoding.frame code++values)) 34
      (last.bits++first 34)=second := by
    funext r;fin_cases r <;> simp [first,second,completeInputFile]
  rw [secondStore] at b
  let third:=completeInputFile values anchor.bits last.bits code []
  have c:=unframe_canonical_executes 45 (0:Fin 48) 17 47 (by decide) (by decide) (by decide)
    second code values rfl rfl
  have thirdStore : Function.update (Function.update second 0 values) 17 (code++second 17)=third := by
    funext r;fin_cases r <;> simp [second,third,completeInputFile]
  rw [thirdStore] at c
  have d:=move_executes 45 (0:Fin 48) 32 47 (by decide) (by decide) (by decide) third rfl
  have finalStore : Function.update (Function.update third 32 (third 0++third 32)) 0 []=
      completeInputFile [] anchor.bits last.bits code values := by
    funext r;fin_cases r <;> simp [third,completeInputFile]
  rw [finalStore] at d
  change Executes _ third (6*values.length+4) _ at d
  have initialStore : initial=inputStore 46 (completeInputWord vista weights anchor last) := by
    funext r;fin_cases r <;> simp [initial,completeInputFile,inputStore]
  rw [initialStore] at a
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  simp only [Encoding.bits_length]
  have length:=completeInputWord_length vista weights anchor last
  have linear : (completeInputWord vista weights anchor last).length+1≤
      ((completeInputWord vista weights anchor last).length+1)^2:=Nat.le_self_pow (by decide) _
  dsimp only [code,values] at *
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
def completeNodeRoles : Fin 17 ↪ Fin 48 :=
  ⟨![17,1,41,0,2,3,4,5,6,7,8,9,10,11,12,13,14],by decide⟩
def completeNodeParser : VerifiedParser 46 17 1 41 (List Executable.Node) (Encoding.list Encoding.node) :=
  DagParser.nodes.relabel completeNodeRoles
abbrev readCompleteNodes : Routine 46 := sequence (pushBit 1 true)
  (sequence completeNodeParser.routine (sequence (clear 17)
    (sequence (clear 1) (ofProgram (ListPrograms.reverseProgram 46 41 46)))))
def completeNodesFile (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) : Store 46 :=
  Function.update (completeInputFile [] anchor.bits last.bits []
    ((Encoding.array Encoding.natural).encode weights)) 46 ((Encoding.array Encoding.node).encode vista.nodes)
theorem readCompleteNodes_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) :
    ∃ time ≤ 3900*((Encoding.vista.encode vista).length+1)^4,
      Executes readCompleteNodes
        (completeInputFile [] anchor.bits last.bits (Encoding.vista.encode vista)
          ((Encoding.array Encoding.natural).encode weights)) time
        (completeNodesFile vista weights anchor last) := by
  let initial:=completeInputFile [] anchor.bits last.bits (Encoding.vista.encode vista)
    ((Encoding.array Encoding.natural).encode weights)
  have a:=pushBit_executes (1:Fin 48) true initial
  have vacant : initial 1=[] := by simp [initial,completeInputFile]
  rw [vacant] at a
  let flagged:=Function.update initial 1 [true]
  have work (r:Fin 48) (member:r∈completeNodeParser.work) : flagged r=[] := by
    change r∈DagParser.nodes.work.map completeNodeRoles at member
    obtain ⟨i,inside,rfl⟩:=Finset.mem_map.mp member
    obtain ⟨n0,n1,n2⟩:=DagParser.nodes.separate i inside
    fin_cases i <;> simp_all [flagged,initial,completeInputFile,completeNodeRoles]
  obtain ⟨parseTime,parseBound,b⟩:=completeNodeParser.executes flagged true []
    (by simp [flagged]) work
  have source : flagged 17=(Encoding.list Encoding.node).encode vista.nodes.toList++
      Encoding.natural.encode vista.bottom := by simp [flagged,initial,completeInputFile] <;> try rfl
  have effect : completeNodeParser.effect (flagged 17)=
      ⟨Encoding.natural.encode vista.bottom,(Encoding.array Encoding.node).encode vista.nodes,true⟩ := by
    rw [source]
    exact DagParser.nodes.roundtrip vista.nodes.toList (Encoding.natural.encode vista.bottom)
  rw [effect] at b
  let parsed:=parseStore 17 1 41 flagged true []
    ⟨Encoding.natural.encode vista.bottom,(Encoding.array Encoding.node).encode vista.nodes,true⟩
  have c:=clear_executes (17:Fin 48) parsed
  have bottom : parsed 17=Encoding.natural.encode vista.bottom := by simp [parsed,parseStore]
  rw [bottom] at c
  let noBottom:=Function.update parsed 17 []
  have d:=clear_executes (1:Fin 48) noBottom
  have status : noBottom 1=[true] := by simp [noBottom,parsed,parseStore]
  rw [status,List.length_singleton] at d
  let cleared:=Function.update noBottom 1 []
  have e:=reverse_executes 46 (41:Fin 48) 46 (by decide) cleared
  have nodes : cleared 41=((Encoding.array Encoding.node).encode vista.nodes).reverse := by
    simp [cleared,noBottom,parsed,parseStore,flagged,initial,completeInputFile]
  have target : cleared 46=[] := by
    simp [cleared,noBottom,parsed,parseStore,flagged,initial,completeInputFile]
  rw [nodes,target,List.length_reverse,List.reverse_reverse,List.append_nil] at e
  have final : Function.update (Function.update cleared 41 []) 46
      ((Encoding.array Encoding.node).encode vista.nodes)=completeNodesFile vista weights anchor last := by
    funext r
    fin_cases r <;> simp [cleared,noBottom,parsed,parseStore,flagged,initial,completeInputFile,completeNodesFile]
  rw [final] at e
  have parsedSize : flagged 17=Encoding.vista.encode vista := by simp [flagged,initial,completeInputFile]
  rw [parsedSize] at parseBound
  change parseTime≤3849*((Encoding.vista.encode vista).length+1)^4 at parseBound
  have split : (Encoding.vista.encode vista).length=
      ((Encoding.array Encoding.node).encode vista.nodes).length+
        (Encoding.natural.encode vista.bottom).length := by
    change (((Encoding.array Encoding.node).encode vista.nodes)++
      Encoding.natural.encode vista.bottom).length=_
    exact List.length_append
  have linear : (Encoding.vista.encode vista).length+1≤((Encoding.vista.encode vista).length+1)^4:=
    Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  change 1+1+(parseTime+1+((Encoding.natural.encode vista.bottom).length+1+1+
    (2+1+(2*((Encoding.array Encoding.node).encode vista.nodes).length+1))))≤
      3900*((Encoding.vista.encode vista).length+1)^4
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
def completeHeaderRoles : FullListWorkspace 31 :=
  ⟨![17,1,2,3,44,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
abbrev readCompleteHeader : Routine 46 := sequence (ofProgram (ListPrograms.copyProgram 45 46 17 47))
  (sequence (pushBit 1 true) (sequence (readListHeader 31 completeHeaderRoles)
    (sequence (clear 17) (clear 1))))
def completeHeaderFile (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) : Store 46 :=
  Function.update (completeNodesFile vista weights anchor last) 44 (List.replicate vista.nodes.size true)
theorem readCompleteHeader_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) :
    ∃ time ≤ 2000*(((Encoding.array Encoding.node).encode vista.nodes).length+1)^3,
      Executes readCompleteHeader (completeNodesFile vista weights anchor last) time
        (completeHeaderFile vista weights anchor last) := by
  let initial:=completeNodesFile vista weights anchor last
  have a:=copy_executes 45 (46:Fin 48) 17 47 (by decide) (by decide) (by decide) initial
    (by simp [initial,completeNodesFile,completeInputFile])
  have source : initial 46=(Encoding.array Encoding.node).encode vista.nodes := by simp [initial,completeNodesFile]
  have vacant : initial 17=[] := by simp [initial,completeNodesFile,completeInputFile]
  rw [source,vacant,List.append_nil] at a
  let copied:=Function.update initial 17 ((Encoding.array Encoding.node).encode vista.nodes)
  have b:=pushBit_executes (1:Fin 48) true copied
  have e1 : copied 1=[] := by simp [copied,initial,completeNodesFile,completeInputFile]
  rw [e1] at b
  let flagged:=Function.update copied 1 [true]
  obtain ⟨headerTime,headerBound,c⟩:=readListHeader_canonical 31 completeHeaderRoles flagged true []
    (by simp [flagged,completeHeaderRoles]) (by
      intro i member
      fin_cases i <;> simp_all [flagged,copied,initial,completeNodesFile,completeInputFile,completeHeaderRoles])
    Encoding.node Encoding.node_positive_length vista.nodes.toList []
    (by simp [flagged,copied,completeHeaderRoles];rfl)
  let parsed:=Function.update (Function.update flagged 17 (Encoding.sequence Encoding.node vista.nodes.toList))
    44 (List.replicate vista.nodes.size true)
  have parsedStore : Function.update (Function.update flagged (completeHeaderRoles 0)
      (Encoding.sequence Encoding.node vista.nodes.toList++[])) (completeHeaderRoles 4)
        (List.replicate vista.nodes.toList.length true)=parsed := by simp [parsed,completeHeaderRoles]
  rw [parsedStore] at c
  have d:=clear_executes (17:Fin 48) parsed
  have table : parsed 17=Encoding.sequence Encoding.node vista.nodes.toList := by simp [parsed]
  rw [table] at d
  let erased:=Function.update parsed 17 []
  have e:=clear_executes (1:Fin 48) erased
  have status : erased 1=[true] := by simp [erased,parsed,flagged]
  rw [status,List.length_singleton] at e
  have final : Function.update erased 1 []=completeHeaderFile vista weights anchor last := by
    funext r
    fin_cases r <;> simp [erased,parsed,flagged,copied,initial,completeHeaderFile,completeNodesFile,completeInputFile]
  rw [final] at e
  have input : flagged (completeHeaderRoles 0)=(Encoding.array Encoding.node).encode vista.nodes := by
    simp [flagged,copied,completeHeaderRoles]
  rw [input] at headerBound
  have bare : (Encoding.sequence Encoding.node vista.nodes.toList).length≤
      ((Encoding.array Encoding.node).encode vista.nodes).length := by
    change _≤(Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList).length
    simp only [List.length_append];omega
  have linear : ((Encoding.array Encoding.node).encode vista.nodes).length+1≤
      (((Encoding.array Encoding.node).encode vista.nodes).length+1)^3:=Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  change 5*((Encoding.array Encoding.node).encode vista.nodes).length+2+1+
    (1+1+(headerTime+1+((Encoding.sequence Encoding.node vista.nodes.toList).length+1+1+2)))≤
      2000*(((Encoding.array Encoding.node).encode vista.nodes).length+1)^3
  omega
end Counting.StackMachine.AuditDescendant
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def descendantSelected (vista : Vista) (steps last ancestor descendant : Nat) : Bool :=
  decide ((vista.node descendant).level=last) && decide (ascend vista steps descendant=some ancestor)
def descendantCountRange (vista : Vista) (steps last ancestor start count : Nat) : Nat :=
  ((List.range' start count).filter (descendantSelected vista steps last ancestor)).length
@[simp] theorem descendantCountRange_zero (vista : Vista) (steps last ancestor start : Nat) :
    descendantCountRange vista steps last ancestor start 0=0 := rfl
theorem descendantCountRange_succ (vista : Vista) (steps last ancestor start count : Nat) :
    descendantCountRange vista steps last ancestor start (count+1)=
      (if descendantSelected vista steps last ancestor start then 1 else 0)+
        descendantCountRange vista steps last ancestor (start+1) count := by
  simp only [descendantCountRange,List.range'_succ,List.filter_cons]
  cases descendantSelected vista steps last ancestor start <;> simp [Nat.add_comm]
theorem descendantCountRange_le (vista : Vista) (steps last ancestor start count : Nat) :
    descendantCountRange vista steps last ancestor start count ≤ count := by
  exact (List.length_filter_le _ _).trans_eq List.length_range'
def auditDescendantAt (vista : Vista) (weights : Array Nat) (anchor last ancestor : Nat) : Bool :=
  decide (descendantCountRange vista (last-anchor) last ancestor 0 vista.nodes.size ≤
    weights[ancestor]?.getD 0)
def auditDescendants (vista : Vista) (weights : Array Nat) (anchor last : Nat) : Bool :=
  (List.range vista.nodes.size).all (fun ancestor=>
    if (vista.node ancestor).level=anchor then auditDescendantAt vista weights anchor last ancestor else true)
theorem descendantCountRange_full (vista : Vista) (steps last ancestor : Nat) :
    descendantCountRange vista steps last ancestor 0 vista.nodes.size=
      ((levelNodes vista last).filter (fun descendant=>ascend vista steps descendant==some ancestor)).length := by
  unfold descendantCountRange levelNodes
  rw [←List.range_eq_range',List.filter_filter]
  congr 2
  funext descendant
  apply Bool.eq_iff_iff.mpr
  simp [descendantSelected,and_comm]
theorem auditDescendants_eq (vista : Vista) (weights : Array Nat) (anchor last : Nat) :
    auditDescendants vista weights anchor last=
      (levelNodes vista anchor).all (fun ancestor=>
        ((levelNodes vista last).filter (fun descendant=>
          ascend vista (last-anchor) descendant==some ancestor)).length ≤ weights[ancestor]?.getD 0) := by
  simp only [auditDescendants,levelNodes,List.all_filter]
  apply congrArg (fun predicate : Nat→Bool=>(List.range vista.nodes.size).all predicate)
  funext ancestor
  rw [auditDescendantAt,descendantCountRange_full]
  by_cases selected : (vista.node ancestor).level=anchor <;> simp [selected,levelNodes]
end Counting.Executable
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def levelRoles : Fin 32 ↪ Fin 40 :=
  ⟨fun r=>if r=30 then 34 else if r=31 then 35 else ⟨r.val,by omega⟩,by decide⟩
def levelTest : Routine 38 := sequence (pushBit 1 true)
  (sequence (relocate AuditPropagation.selectedLevel levelRoles)
    (sequence (clear 1) (clear 18)))
theorem levelTest_executes (store : Store 38) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (last : Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (indexAt : (store 18).length=index.val) (target : store 34=last.bits)
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → r≠18 → r≠24 → r≠25 → store r=[]) :
    ∃ time ≤ 9000*((store 17).length+last.size+1)^4,
      Executes levelTest store time
        (Function.update (Function.update store 18 []) 35
          (decide ((vista.node index.val).level=last)::store 35)) := by
  have status:=pushBit_executes (1:Fin 40) true store
  rw [empty 1 (by decide) (by decide) (by decide) (by decide) (by decide)] at status
  let ready:=Function.update store 1 [true]
  let localStore : Store 30:=ready ∘ levelRoles
  let selected : Fin vista.nodes.toList.length:=⟨index.val,by simpa only [Array.length_toList] using index.isLt⟩
  have nodeSame : vista.nodes.toList[selected]=vista.node index.val := by
    change vista.nodes.toList[index.val]=vista.node index.val
    simp only [Executable.Vista.node,Array.getElem_toList,Array.getElem?_eq_getElem index.isLt,Option.getD_some]
  obtain ⟨time,bound,run⟩:=AuditPropagation.selectedLevel_executes localStore true []
    (by simp [localStore,ready,levelRoles]) (by
      intro r small different
      have r30 : r≠30 := by intro same;subst r;norm_num at small
      have r31 : r≠31 := by intro same;subst r;norm_num at small
      have r1 : (⟨r.val,by omega⟩ : Fin 40)≠1 := by
        intro same
        apply different
        exact Fin.ext (congrArg (fun q : Fin 40=>q.val) same)
      simp only [localStore,Function.comp_apply,levelRoles,Function.Embedding.coeFn_mk,
        if_neg r30,if_neg r31,ready,Function.update_of_ne r1]
      apply empty (⟨r.val,by omega⟩ : Fin 40) (by change r.val ≤ 28;omega)
      all_goals
        intro same
        have equal:=congrArg (fun q : Fin 40=>q.val) same
        dsimp at equal
        omega)
    (by simp [localStore,ready,levelRoles,empty]) vista.nodes.toList selected []
    (by simp [localStore,ready,levelRoles,source])
    (by simpa [localStore,ready,levelRoles,selected] using indexAt)
    last (by simp [localStore,ready,levelRoles,target])
  have actualNode : vista.nodes.toList[selected].level=(vista.node index.val).level := congrArg (·.level) nodeSame
  rw [actualNode] at run
  let checked:=Function.update ready 35 (decide ((vista.node index.val).level=last)::store 35)
  have relocated : Executes (relocate AuditPropagation.selectedLevel levelRoles) ready time checked := by
    apply relocate_executes_frame AuditPropagation.selectedLevel levelRoles ready checked localStore
      (Function.update localStore 31 (decide ((vista.node index.val).level=last)::localStore 31)) time rfl _ _ run
    · intro r
      fin_cases r <;> simp [checked,localStore,ready,levelRoles]
    · intro r outside
      have different : r≠35 := fun same=>outside 31 (by simpa [levelRoles] using same.symm)
      simp [checked,different]
  have clearStatus:=clear_executes (1:Fin 40) checked
  have statusAt : checked 1=[true] := by simp [checked,ready]
  rw [statusAt] at clearStatus
  let cleared:=Function.update checked 1 []
  have clearIndex:=clear_executes (18:Fin 40) cleared
  have counterLength : (cleared 18).length=index.val := by simpa [cleared,checked,ready] using indexAt
  rw [counterLength] at clearIndex
  have final : Function.update cleared 18 []=
      Function.update (Function.update store 18 []) 35
        (decide ((vista.node index.val).level=last)::store 35) := by
    funext r
    by_cases r1 : r=1 <;> by_cases r18 : r=18 <;> by_cases r35 : r=35 <;>
      simp [cleared,checked,ready,r1,r18,r35,empty]
  rw [final] at clearIndex
  refine ⟨_,?_,status.sequence (relocated.sequence (clearStatus.sequence clearIndex))⟩
  have tableLength : (localStore 17).length=(store 17).length := by simp [localStore,ready,levelRoles]
  rw [tableLength] at bound
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  rw [Array.length_toList,←source] at nodes
  let K:=(store 17).length+last.size+1
  have linear : K ≤ K^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^4:=Nat.one_le_pow _ _ (by dsimp only [K];omega)
  have indexBound : index.val ≤ K := by have:=index.isLt;dsimp only [K];omega
  change time ≤ 8000*K^4 at bound
  change 1+1+(time+1+((List.length [true]+1)+1+(index.val+1))) ≤ 9000*K^4
  simp only [List.length_cons,List.length_nil]
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditAscend
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem nodeRead_outside (nodes : List Executable.Node) (index : Nat)
    (outside : nodes.length ≤ index) :
    (DagParser.nodeReadEffect index (Encoding.sequence Encoding.node nodes)).accepted=false := by
  have suffix (count : Nat) (values : List Executable.Node) :
      (manyEffect DagParser.node.effect count (Encoding.sequence Encoding.node values)).suffix=
        Encoding.sequence Encoding.node (values.drop count) := by
    induction count generalizing values with
    | zero => rfl
    | succ count ih =>
      cases values with
      | nil =>
        have bound:=DagParser.node.many_suffix_le (count+1) []
        exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero bound)
      | cons value values =>
        simp only [Encoding.sequence,manyEffect,productEffect,DagParser.node.roundtrip,List.drop_succ_cons]
        exact ih values
  have emptyRejected : (DagParser.node.effect []).accepted=false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    obtain ⟨node,suffix,impossible⟩:=(DagParser.node.accepts_iff []).mp accepted
    have lengths:=congrArg List.length impossible
    have positive : 0<(Encoding.node.encode node).length := by
      rw [Encoding.node_length];unfold Encoding.nodeBits;omega
    simp only [List.length_append,List.length_nil] at lengths
    omega
  simp only [DagParser.nodeReadEffect,readEffect,productEffect,skipEffect,suffix,
    List.drop_eq_nil_of_le outside,Encoding.sequence,emptyRejected,Bool.and_false]
def readMetadata : Routine 18 := sequence (DagValidation.headerRoutine 14 DagValidation.selectedHeaderRoles)
  (clearRegisters [0,1,3,19])
def readParent : Routine 18 := sequence DagParser.preservingNodeRead
  (branchRoutine 1 readMetadata (clear 19))
theorem readMetadata_executes (store : Store 18) (node : Executable.Node)
    (source : store 19=Encoding.node.encode node)
    (empty : ∀ r : Fin 20,r∈([0,1,2,3,4] : List (Fin 20)) → store r=[]) :
    ∃ time ≤ 20*((Encoding.node.encode node).length+1),
      Executes readMetadata store time
        (Function.update (Function.update store 19 []) 2 (DagValidation.parentCode node).bits) := by
  obtain ⟨time,bound,a⟩:=DagValidation.header_executes 14 DagValidation.selectedHeaderRoles store
    (by simpa [DagValidation.selectedHeaderRoles] using empty 4 (by simp))
  let parsed:=DagValidation.headerStore 14 DagValidation.selectedHeaderRoles store
  have decoded : DagValidation.header (Encoding.node.encode node)=
      ⟨node.level.bits,(DagValidation.parentCode node).bits,[node.leader],DagValidation.nodeSuffix node,true⟩ := by
    simpa only [List.append_nil,DagValidation.nodeSuffix] using DagValidation.header_node node []
  have nodeLength : 1≤(Encoding.node.encode node).length := by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have metadataBound:=DagValidation.node_metadata_size_le node
  have suffixBound:=DagValidation.nodeSuffix_length_le node
  have size (r : Fin 20) (member : r∈([0,1,3,19] : List (Fin 20))) :
      (parsed r).length ≤ (Encoding.node.encode node).length := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    all_goals
      simp [parsed,DagValidation.headerStore,DagValidation.selectedHeaderRoles,
        source,decoded,empty,Encoding.bits_length]
      omega
  obtain ⟨clearTime,clearBound,b⟩:=DagValidation.clear_selected_executes [0,1,3,19] parsed _ size
  have final : clearedStore [0,1,3,19] parsed=
      Function.update (Function.update store 19 []) 2 (DagValidation.parentCode node).bits := by
    funext r
    fin_cases r <;> simp [clearedStore,parsed,DagValidation.headerStore,
      DagValidation.selectedHeaderRoles,source,decoded,empty]
  rw [final] at b
  change time ≤ 6*(store 19).length+17 at bound
  rw [source] at bound
  change clearTime ≤ 4*((Encoding.node.encode node).length+2) at clearBound
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditAscend
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem readParent_executes (store : Store 18) (nodes : List Executable.Node)
    (source : store 17=Encoding.sequence Encoding.node nodes)
    (status : store 1=[true])
    (empty : ∀ r : Fin 20,r≠1 → r≠17 → r≠18 → store r=[]) :
    ∃ time ≤ 10000*((store 17).length+(store 18).length+1)^4,
      Executes readParent store time
        (Function.update (Function.update store 1 []) 2
          (DagValidation.parentCode (nodes[(store 18).length]?.getD default)).bits) := by
  let index:=(store 18).length
  have work (r : Fin 17) (different : r≠1) : store (DagParser.nodeRoles r)=[] := by
    apply empty (DagParser.nodeRoles r)
    · exact fun eq=>different (DagParser.nodeRoles.injective eq)
    · intro eq;have := congrArg (fun r : Fin 20=>r.val) eq;dsimp [DagParser.nodeRoles] at this;omega
    · intro eq;have := congrArg (fun r : Fin 20=>r.val) eq;dsimp [DagParser.nodeRoles] at this;omega
  let K:=(store 17).length+index+1
  have positive : 1≤ K := by dsimp only [K];omega
  have linear : K≤ K^4 := Nat.le_self_pow (by decide) _
  have sourceBound : (store 17).length+1≤ K := by dsimp only [K];omega
  have indexBound : 2*index+3≤3*K := by dsimp only [K];omega
  have readerBound : (2*index+3)*2029*((store 17).length+1)^3 ≤ 6087*K^4 := by
    calc
      _ ≤ (3*K)*2029*K^3 := by gcongr
      _ = _ := by ring
  by_cases inside : index<nodes.length
  · let selected : Fin nodes.length:=⟨index,inside⟩
    obtain ⟨time,bound,a⟩:=DagParser.preservingNodeRead_get store true [] status work
      (empty 19 (by decide) (by decide) (by decide)) nodes selected [] (by simpa using source) rfl
    let read:=Function.update store 19 (Encoding.node.encode nodes[selected])
    let popped:=Function.update read 1 []
    obtain ⟨metadataTime,metadataBound,b⟩:=readMetadata_executes popped nodes[selected]
      (by simp [popped,read]) (by
        intro r member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl|rfl|rfl <;> simp [popped,read,empty])
    have branch:=branch_executes_true (1:Fin 20) readMetadata (clear 19) read
      (Function.update (Function.update popped 19 []) 2 (DagValidation.parentCode nodes[selected]).bits)
      [] metadataTime (by simp [read,status]) b
    have final : Function.update (Function.update popped 19 []) 2 (DagValidation.parentCode nodes[selected]).bits=
        Function.update (Function.update store 1 []) 2
          (DagValidation.parentCode (nodes[(store 18).length]?.getD default)).bits := by
      funext r
      by_cases a:r=1 <;> by_cases b:r=2 <;> by_cases c:r=19 <;>
        simp [popped,read,a,b,c,empty,selected,index,List.getElem?_eq_getElem inside]
    rw [final] at branch
    have nodeBound:=DagValidation.node_sequence_member_le nodes nodes[selected] (List.getElem_mem selected.isLt)
    rw [←source] at nodeBound
    refine ⟨_,?_,a.sequence branch⟩
    change _ ≤ 10000*K^4
    change time ≤ (2*index+3)*2029*((store 17).length+1)^3+6*(store 17).length+7*index+14 at bound
    dsimp only [K,index] at linear readerBound bound ⊢
    omega
  · obtain ⟨time,bound,a⟩:=DagParser.preservingNodeRead_executes store true [] status work
      (empty 19 (by decide) (by decide) (by decide))
    let effect:=DagParser.nodeReadEffect index (store 17)
    have rejected : effect.accepted=false := by
      rw [show effect=DagParser.nodeReadEffect index (Encoding.sequence Encoding.node nodes) by simp [effect,source]]
      exact nodeRead_outside nodes index (by omega)
    let read:=DagParser.preservingNodeStore store true [] effect
    let popped:=Function.update read 1 []
    have b:=clear_executes (19:Fin 20) popped
    have output : popped 19=effect.code := by simp [popped,read,DagParser.preservingNodeStore]
    rw [output] at b
    have branch:=branch_executes_false (1:Fin 20) readMetadata (clear 19) read
      (Function.update popped 19 []) [] (effect.code.length+1)
      (by simp [read,DagParser.preservingNodeStore,rejected]) b
    have final : Function.update popped 19 []=Function.update (Function.update store 1 []) 2
        (DagValidation.parentCode (nodes[(store 18).length]?.getD default)).bits := by
      have missing : nodes[(store 18).length]?=none := List.getElem?_eq_none (by omega)
      simp only [missing,Option.getD_none]
      change Function.update popped 19 []=Function.update (Function.update store 1 []) 2 []
      funext r
      by_cases a:r=1 <;> by_cases b:r=2 <;> by_cases c:r=19 <;>
        simp [popped,read,DagParser.preservingNodeStore,a,b,c,empty]
    rw [final] at branch
    have codeBound:=DagParser.node.read_code_le index (store 17)
    change effect.code.length ≤ 2029*((store 17).length+1)^3 at codeBound
    have cube : ((store 17).length+1)^3 ≤ K^4 := by
      calc
        _ ≤ K^3 := Nat.pow_le_pow_left sourceBound 3
        _ ≤ K^4 := Nat.pow_le_pow_right positive (by decide)
    refine ⟨_,?_,a.sequence branch⟩
    change _ ≤ 10000*K^4
    change time ≤ (2*index+3)*2029*((store 17).length+1)^3+6*(store 17).length+7*index+14 at bound
    dsimp only [K,index] at linear readerBound bound cube ⊢
    omega
end Counting.StackMachine.AuditAscend
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditAscend
open EncodingPrograms
def indexCode (reference : Option Nat) : Nat := reference.map (·+1) |>.getD 0
def nextCode (vista : Executable.Vista) (code : Nat) : Nat :=
  if code=0 then 0 else indexCode (vista.node (code-1)).parent
def walkCode (vista : Executable.Vista) : Nat → Nat → Nat
  | 0,code => code
  | steps+1,code => walkCode vista steps (nextCode vista code)
theorem walkCode_ascend (vista : Executable.Vista) (steps : Nat) (reference : Option Nat) :
    walkCode vista steps (indexCode reference)=indexCode (reference.bind (Executable.ascend vista steps)) := by
  induction steps generalizing reference with
  | zero => cases reference <;> rfl
  | succ steps ih =>
    cases reference with
    | none =>
      change walkCode vista steps 0=0
      exact ih none
    | some index =>
      simpa only [walkCode,indexCode,Option.map_some,Option.getD_some,nextCode,
        Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false,Nat.add_sub_cancel,
        Option.bind_some,Executable.ascend] using ih (vista.node index).parent
theorem nextCode_size (vista : Executable.Vista) (code : Nat) :
    (nextCode vista code).size ≤ (Encoding.sequence Encoding.node vista.nodes.toList).length := by
  by_cases zero : code=0
  · simp [nextCode,zero]
  · rw [nextCode,if_neg zero]
    by_cases inside : code-1<vista.nodes.size
    · let selected:=vista.nodes[code-1]
      have metadata:=DagValidation.node_metadata_size_le selected
      have member : selected∈vista.nodes.toList := by
        exact Array.getElem_mem_toList inside
      have bound:=DagValidation.node_sequence_member_le vista.nodes.toList selected member
      have nodeEq : vista.node (code-1)=selected := by
        simp [Executable.Vista.node,Array.getElem?_eq_getElem inside,selected]
      rw [nodeEq]
      change (DagValidation.parentCode selected).size ≤ _
      omega
    · have absent : vista.node (code-1)=default := by
        simp [Executable.Vista.node,Array.getElem?_eq_none (by omega : vista.nodes.size≤ code-1)]
      rw [absent]
      change 0≤ _
      omega
theorem walkCode_size (vista : Executable.Vista) (steps code : Nat) :
    (walkCode vista steps code).size ≤
      max code.size (Encoding.sequence Encoding.node vista.nodes.toList).length := by
  induction steps generalizing code with
  | zero => exact Nat.le_max_left _ _
  | succ steps ih =>
    have after:=ih (nextCode vista code)
    have next:=nextCode_size vista code
    change (walkCode vista steps (nextCode vista code)).size ≤ _
    omega
end Counting.StackMachine.AuditAscend
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def auditAncestor (vista : Vista) (weights : Array Nat) (anchor last ancestor : Nat) : Bool :=
  if (vista.node ancestor).level=anchor then auditDescendantAt vista weights anchor last ancestor else true
def auditDescendantRange (vista : Vista) (weights : Array Nat) (anchor last start count : Nat) : Bool :=
  (List.range' start count).all (auditAncestor vista weights anchor last)
@[simp] theorem auditDescendantRange_zero (vista : Vista) (weights : Array Nat) (anchor last start : Nat) :
    auditDescendantRange vista weights anchor last start 0=true := rfl
theorem auditDescendantRange_succ (vista : Vista) (weights : Array Nat) (anchor last start count : Nat) :
    auditDescendantRange vista weights anchor last start (count+1)=
      (auditAncestor vista weights anchor last start &&
        auditDescendantRange vista weights anchor last (start+1) count) := by
  simp only [auditDescendantRange,List.range'_succ,List.all_cons]
theorem auditDescendantRange_full (vista : Vista) (weights : Array Nat) (anchor last : Nat) :
    auditDescendantRange vista weights anchor last 0 vista.nodes.size=auditDescendants vista weights anchor last := by
  rw [auditDescendantRange,auditDescendants,List.range_eq_range']
  rfl
end Counting.Executable
end
section
namespace Counting.StackMachine.ProtocolVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev readDepth : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 20 18 51))
  (sequence (discardBit 18)
    (sequence (relocate RealizabilityCheck.supplyHeader AuditPrefix.depthHeaderRoles)
      (sequence (ofProgram (ListPrograms.copyProgram 49 0 42 51))
        (clearRegisters AuditPrefix.depthMetadata))))
theorem readDepth_executes (store : Store 50) (vista : Executable.Vista) (valid : vista.valid=true)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e42 : store 42=[]) (e51 : store 51=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true) :
    ∃ time≤ 10000*((store 17).length+1)^4,
      Executes readDepth store time (Function.update store 42 (vista.node vista.bottom).level.bits) := by
  have bottomLast:=AuditPrefix.valid_bottom_last vista valid
  have inside:=RealizabilityVerifier.bottom_inside vista valid
  let index:Fin vista.nodes.toList.length:=⟨vista.bottom,by simpa using inside⟩
  let node:=vista.node vista.bottom
  have nodeSame : vista.nodes.toList[index]=node := by
    simp [index,node,Executable.Vista.node,Array.getElem?_eq_getElem inside]
  have a:=copy_executes 49 (20:Fin 52) 18 51 (by decide) (by decide) (by decide) store e51
  rw [nodeCount,e18,List.append_nil,List.length_replicate] at a
  let copied:=Function.update store 18 (List.replicate vista.nodes.size true)
  have b:=discardBit_executes (18:Fin 52) copied
  have countTail : (copied 18).tail=List.replicate vista.bottom true := by
    simp [copied,←bottomLast,List.replicate_succ]
  rw [countTail] at b
  let indexed:=Function.update store 18 (List.replicate vista.bottom true)
  have bResult : Function.update copied 18 (List.replicate vista.bottom true)=indexed := by
    simp [copied,indexed]
  rw [bResult] at b
  let localStore:Store 28:=indexed ∘ AuditPrefix.depthHeaderRoles
  have localWork (r:Fin 30) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    have diff:AuditPrefix.depthHeaderRoles r≠1 := by
      intro equal;apply different;exact Fin.ext (congrArg (fun q:Fin 52=>q.val) equal)
    have diff18:AuditPrefix.depthHeaderRoles r≠18 := by
      intro equal;have:=congrArg (fun q:Fin 52=>q.val) equal
      simp only [AuditPrefix.depthHeaderRoles,Function.Embedding.coeFn_mk] at this
      omega
    simpa [localStore,indexed,diff18] using work (AuditPrefix.depthHeaderRoles r) small diff
  obtain ⟨headerTime,headerBound,c⟩:=RealizabilityCheck.supplyHeader_executes localStore accepted tail
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,status]) localWork
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,e19]) vista.nodes.toList index suffix
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,source])
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,index])
  rw [nodeSame] at c
  let parsed:=AuditPrefix.depthParsed indexed node
  have header : Executes (relocate RealizabilityCheck.supplyHeader AuditPrefix.depthHeaderRoles) indexed headerTime parsed := by
    apply relocate_executes_frame RealizabilityCheck.supplyHeader AuditPrefix.depthHeaderRoles indexed parsed
      localStore _ headerTime rfl _ _ c
    · intro r;fin_cases r <;> simp [parsed,AuditPrefix.depthParsed,AuditPrefix.depthHeaderRoles,localStore,RealizabilityCheck.supplyHeaderStore]
    · intro r outside
      have n0:r≠0 := by intro equal;subst r;exact outside 0 rfl
      have n2:r≠2 := by intro equal;subst r;exact outside 2 rfl
      have n3:r≠3 := by intro equal;subst r;exact outside 3 rfl
      have n19:r≠19 := by intro equal;subst r;exact outside 19 rfl
      simp [parsed,AuditPrefix.depthParsed,n0,n2,n3,n19]
  have d:=copy_executes 49 (0:Fin 52) 42 51 (by decide) (by decide) (by decide) parsed
    (by simp [parsed,AuditPrefix.depthParsed,indexed,e51])
  have depth:parsed 0=node.level.bits := by simp [parsed,AuditPrefix.depthParsed]
  have vacant:parsed 42=[] := by simp [parsed,AuditPrefix.depthParsed,indexed,e42]
  rw [depth,vacant,List.append_nil] at d
  let saved:=Function.update parsed 42 node.level.bits
  have nodeLength:=DagValidation.node_sequence_member_le vista.nodes.toList node
    (by rw [←nodeSame];exact List.getElem_mem index.isLt)
  have nodeBound : (Encoding.node.encode node).length≤ (store 17).length := by
    rw [source,List.length_append];omega
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have countBound : vista.nodes.size≤ (store 17).length := by
    rw [source,List.length_append];simp only [Array.length_toList] at nodes;omega
  have metadata:=DagValidation.node_metadata_size_le node
  have suffixBound:=DagValidation.nodeSuffix_length_le node
  obtain ⟨cleanTime,cleanBound,e⟩:=DagValidation.clear_selected_executes AuditPrefix.depthMetadata saved
    (store 17).length (by
      intro r member
      simp only [AuditPrefix.depthMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl
      · change node.level.bits.length≤ _;rw [Encoding.bits_length];omega
      · change (DagValidation.parentCode node).bits.length≤ _;rw [Encoding.bits_length];omega
      · change (1:Nat)≤ _;omega
      · change (List.replicate vista.bottom true).length≤ _;rw [List.length_replicate];omega
      · change (DagValidation.nodeSuffix node).length≤ _;omega)
  have final : clearedStore AuditPrefix.depthMetadata saved=Function.update store 42 node.level.bits := by
    funext r;fin_cases r <;> simp [clearedStore,AuditPrefix.depthMetadata,saved,parsed,AuditPrefix.depthParsed,indexed,work,e18,e19]
  rw [final] at e
  have tableAt : (localStore 17).length=(store 17).length := by simp [localStore,indexed,AuditPrefix.depthHeaderRoles]
  rw [tableAt] at headerBound
  let S:=(store 17).length+1
  have linear:S≤ S^4:=Nat.le_self_pow (by decide) _
  have one:1≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change cleanTime≤ 5*((store 17).length+2) at cleanBound
  refine ⟨_,?_,a.sequence (b.sequence (header.sequence (d.sequence e)))⟩
  change 5*vista.nodes.size+2+1+(1+1+(headerTime+1+(5*node.level.bits.length+2+1+cleanTime)))≤ 10000*S^4
  rw [Encoding.bits_length]
  dsimp only [S] at linear one ⊢
  omega
end Counting.StackMachine.ProtocolVista
end
section
namespace Counting.StackMachine.CoreSchedule
open Routine EncodingPrograms ProtocolSchedule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def candidate (leaders round : Nat) : Option (Nat×Nat) :=
  if round%2=1 then
    if leaders≤ round/2+1 then some (round/2+1,round/2+1) else none
  else none
def minimumRoles : Fin 6 ↪ Fin 16 := ⟨![8,10,2,3,4,5],by decide⟩
abbrev compareMinimum : Routine 14 := Binary.preservingComparison 10 minimumRoles
theorem compareMinimum_executes (leaders round m last : Nat) :
    ∃ time≤ 7*(leaders.size+m.size)+9,
      Executes compareMinimum (fields leaders round m last []) time
        (fields leaders round m last [decide (leaders≤ m)]) := by
  have run:=Binary.preservingComparison_executes 10 minimumRoles (fields leaders round m last []) rfl rfl rfl
  change Executes _ _ (Binary.preservingCompareCost leaders.bits m.bits)
    (Function.update (fields leaders round m last []) 2 [Binary.compareBits true leaders.bits m.bits]) at run
  rw [compare_natural] at run
  have target:Function.update (fields leaders round m last []) 2 [decide (leaders≤ m)]=
      fields leaders round m last [decide (leaders≤ m)] := by
    funext r;by_cases flag:r=2 <;> simp [fields,file,flag]
  rw [target] at run
  exact ⟨_,by simpa only [Encoding.bits_length] using Binary.preservingCompareCost_le leaders.bits m.bits,run⟩
abbrev checkMinimum : Routine 14 := sequence compareMinimum (branchRoutine 2 emitCandidate reject)
theorem checkMinimum_executes (leaders round m last : Nat) :
    ∃ time output,time≤ 30*(leaders.size+m.size+last.size+1) ∧
      Executes checkMinimum (fields leaders round m last []) time output ∧
      output 1=outputWord (if leaders≤ m then some (m,last) else none) := by
  obtain ⟨a,abound,arun⟩:=compareMinimum_executes leaders round m last
  by_cases enough:leaders≤ m
  · simp only [enough,decide_true] at arun
    have b:=emitCandidate_executes leaders round m last
    have branch:=branch_executes_true (2:Fin 16) emitCandidate reject
      (fields leaders round m last [true]) _ [] _
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,arun.sequence branch,by simp [file,enough]⟩
  · simp only [enough,decide_false] at arun
    obtain ⟨output,b,result⟩:=reject_executes leaders round m last
    have branch:=branch_executes_false (2:Fin 16) emitCandidate reject
      (fields leaders round m last [false]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,_,by omega,arun.sequence branch,by simpa [enough] using result⟩
abbrev choose : Routine 14 := sequence incrementCandidate (sequence saveLast checkMinimum)
theorem choose_executes (leaders round half : Nat) :
    ∃ time output,time≤ 150*(leaders.size+half.size+1) ∧
      Executes choose (fields leaders round half 0 []) time output ∧
      output 1=outputWord (if leaders≤ half+1 then some (half+1,half+1) else none) := by
  obtain ⟨a,abound,arun⟩:=incrementCandidate_executes leaders round half 0
  have brun:=saveLast_executes leaders round (half+1)
  obtain ⟨c,output,cbound,crun,result⟩:=checkMinimum_executes leaders round (half+1) (half+1)
  have size:=size_succ_bound half
  exact ⟨_,output,by omega,arun.sequence (brun.sequence crun),result⟩
abbrev body : Routine 14 := sequence readRound (branchRoutine 2 choose reject)
theorem body_executes (leaders round : Nat) :
    ∃ time output,time≤ 200*(leaders.size+round.size+1) ∧
      Executes body (fields leaders round 0 0 []) time output ∧
      output 1=outputWord (candidate leaders round) := by
  have a:=readRound_executes leaders round
  have halfBits:(round/2).size≤ round.size:=Nat.size_le_size (Nat.div_le_self round 2)
  by_cases odd:round%2=1
  · simp only [odd,decide_true] at a
    obtain ⟨b,output,bbound,brun,result⟩:=choose_executes leaders round (round/2)
    have branch:=branch_executes_true (2:Fin 16) choose reject
      (fields leaders round (round/2) 0 [true]) output [] b
      (by simp [fields,file]) (by rw [fields_pop_flag];exact brun)
    exact ⟨_,output,by omega,a.sequence branch,by simpa [candidate,odd] using result⟩
  · simp only [odd,decide_false] at a
    obtain ⟨output,b,result⟩:=reject_executes leaders round (round/2) 0
    have branch:=branch_executes_false (2:Fin 16) choose reject
      (fields leaders round (round/2) 0 [false]) output [] 1
      (by simp [fields,file]) (by rw [fields_pop_flag];exact b)
    exact ⟨_,output,by omega,a.sequence branch,by simpa [candidate,odd] using result⟩
abbrev completeRaw : Routine 14 := sequence parse body
abbrev complete : Routine 14 := isolate completeRaw
theorem complete_executes (leaders round : Nat) :
    ∃ time≤ 4000*((inputWord leaders round).length+1),
      Executes complete (inputStore 14 (inputWord leaders round)) time
        (outputStore 14 (outputWord (candidate leaders round))) := by
  have a:=parse_executes leaders round
  obtain ⟨b,output,bbound,brun,result⟩:=body_executes leaders round
  have rawRun:=a.sequence brun
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ 210*(leaders.size+round.size+1) ∧
      HaltsAt completeRaw.program (inputWord leaders round) time last ∧
      last.store 1=outputWord (candidate leaders round) :=
    ⟨_,finish,by omega,⟨ran,halted⟩,by rw [stored];exact result⟩
  obtain ⟨time,bounded,run⟩:=isolate_halts completeRaw (inputWord leaders round)
    (outputWord (candidate leaders round)) _ rawHalt
  refine ⟨time,bounded.trans ?_,run⟩
  simp only [inputWord,List.length_append,Encoding.natural_length]
  omega
end Counting.StackMachine.CoreSchedule
end
section
namespace Counting.StackMachine.Routine
open EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev BinaryEmitterWorkspace (extra : Nat) := Fin 4 ↪ Fin (extra+4)
def emitBinary (extra : Nat) (w : BinaryEmitterWorkspace extra) : Routine (extra+2) :=
  sequence (frameRoutine (extra+1) (w 0) (w 2) (w 3))
    (ofProgram (ListPrograms.reverseProgram (extra+2) (w 2) (w 1)))
theorem emitBinary_executes (extra : Nat) (w : BinaryEmitterWorkspace extra)
    (store : Store (extra+2)) (buffer : store (w 2)=[]) (scratch : store (w 3)=[]) :
    Executes (emitBinary extra w) store (9*(store (w 0)).length+8)
      (Function.update (Function.update store (w 0) []) (w 1)
        ((Encoding.frame (store (w 0))).reverse++store (w 1))) := by
  have ne (i j : Fin 4) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  have framing:=frame_executes (extra+1) (w 0) (w 2) (w 3)
    (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 2 3 (by decide)) store scratch
  let framed:=Function.update (Function.update store (w 0) []) (w 2) (Encoding.frame (store (w 0)))
  have frameFinal : frameResult (extra+1) (w 0) (w 2) (w 3) store=framed := by
    funext r
    by_cases a : r=w 0
    · subst r;simp [framed,frameResult,w.injective.eq_iff]
    · by_cases b : r=w 2
      · subst r;simp [framed,frameResult,w.injective.eq_iff,buffer]
      · by_cases c : r=w 3
        · subst r;simp [framed,frameResult,w.injective.eq_iff,scratch]
        · simp [framed,frameResult,a,b,c]
  rw [frameFinal] at framing
  have reversing:=reverse_executes (extra+2) (w 2) (w 1) (ne 2 1 (by decide)) framed
  have sourceAt : framed (w 2)=Encoding.frame (store (w 0)) := by simp [framed]
  have outputAt : framed (w 1)=store (w 1) := by simp [framed,w.injective.eq_iff]
  rw [sourceAt,outputAt] at reversing
  have final : Function.update (Function.update framed (w 2) []) (w 1)
      ((Encoding.frame (store (w 0))).reverse++store (w 1))=
      Function.update (Function.update store (w 0) []) (w 1)
      ((Encoding.frame (store (w 0))).reverse++store (w 1)) := by
    funext r
    by_cases b : r=w 2
    · subst r;simp [w.injective.eq_iff,buffer]
    · simp [framed,Function.update_apply,b]
  rw [final] at reversing
  have combined:=framing.sequence reversing
  simpa only [emitBinary,Encoding.frame_length,
    show 5*(store (w 0)).length+4+1+(2*(2*(store (w 0)).length+1)+1)=9*(store (w 0)).length+8 by omega] using combined
abbrev BinaryPairEmitterWorkspace (extra : Nat) := Fin 5 ↪ Fin (extra+5)
variable {extra : Nat}
def BinaryPairEmitterWorkspace.first (w : BinaryPairEmitterWorkspace extra) : BinaryEmitterWorkspace (extra+1) :=
  (⟨![0,2,3,4],by decide⟩ : Fin 4 ↪ Fin 5).trans w
def BinaryPairEmitterWorkspace.second (w : BinaryPairEmitterWorkspace extra) : BinaryEmitterWorkspace (extra+1) :=
  (⟨![1,2,3,4],by decide⟩ : Fin 4 ↪ Fin 5).trans w
def emitBinaryPair (extra : Nat) (w : BinaryPairEmitterWorkspace extra) : Routine (extra+3) :=
  sequence (emitBinary (extra+1) w.first) (emitBinary (extra+1) w.second)
theorem emitBinaryPair_executes (extra : Nat) (w : BinaryPairEmitterWorkspace extra)
    (store : Store (extra+3)) (buffer : store (w 3)=[]) (scratch : store (w 4)=[]) :
    Executes (emitBinaryPair extra w) store (9*((store (w 0)).length+(store (w 1)).length)+17)
      (Function.update (Function.update (Function.update store (w 0) []) (w 1) []) (w 2)
        ((Encoding.frame (store (w 0))++Encoding.frame (store (w 1))).reverse++store (w 2))) := by
  have first:=emitBinary_executes (extra+1) w.first store buffer scratch
  let middle:=Function.update (Function.update store (w 0) []) (w 2)
    ((Encoding.frame (store (w 0))).reverse++store (w 2))
  change Executes (emitBinary (extra+1) w.first) store (9*(store (w 0)).length+8) middle at first
  have second:=emitBinary_executes (extra+1) w.second middle
    (by simp [BinaryPairEmitterWorkspace.second,middle,w.injective.eq_iff,buffer])
    (by simp [BinaryPairEmitterWorkspace.second,middle,w.injective.eq_iff,scratch])
  have sourceAt : middle (w.second 0)=store (w 1) := by simp [BinaryPairEmitterWorkspace.second,middle,w.injective.eq_iff]
  rw [sourceAt] at second
  have final : Function.update (Function.update middle (w.second 0) []) (w.second 1)
      ((Encoding.frame (store (w 1))).reverse++middle (w.second 1))=
      Function.update (Function.update (Function.update store (w 0) []) (w 1) []) (w 2)
      ((Encoding.frame (store (w 0))++Encoding.frame (store (w 1))).reverse++store (w 2)) := by
    funext r
    by_cases a : r=w 2
    · subst r;simp [BinaryPairEmitterWorkspace.second,middle,List.reverse_append,List.append_assoc]
    · simp [BinaryPairEmitterWorkspace.second,middle,Function.update_apply,a]
  rw [final] at second
  simpa only [emitBinaryPair,show 9*(store (w 0)).length+8+1+(9*(store (w 1)).length+8)=
    9*((store (w 0)).length+(store (w 1)).length)+17 by omega] using first.sequence second
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def selectMatch : Routine 30 :=
  branchRoutine 20 (sequence (clear 19) (pushBit 19 true))
    (branchRead 19 (skip 30) (pushBit 18 true))
def selected (store : Store 30) (found matched : Bool) : Store 30 :=
  Function.update (Function.update (Function.update store 20 []) 19 [found || matched]) 18
    (if found || matched then store 18 else true::store 18)
theorem selectMatch_executes (store : Store 30) (found matched : Bool)
    (foundAt : store 19=[found]) (matchedAt : store 20=[matched]) :
    ∃ time ≤ 5, Executes selectMatch store time (selected store found matched) := by
  let ready := Function.update store 20 []
  cases matched with
  | true =>
    have cleared := clear_executes (19:Fin 32) ready
    have value : ready 19=[found] := by simp [ready,foundAt]
    rw [value] at cleared
    have pushed := pushBit_executes (19:Fin 32) true (Function.update ready 19 [])
    simp only [Function.update_self,Function.update_idem] at pushed
    have ran := branch_executes_true (20:Fin 32)
      (sequence (clear 19) (pushBit 19 true)) (branchRead 19 (skip 30) (pushBit 18 true))
      store (Function.update ready 19 [true]) [] 4 matchedAt (cleared.sequence pushed)
    have final : selected store found true=Function.update ready 19 [true] := by
      funext r
      fin_cases r <;> simp [selected,ready]
    exact ⟨5,by decide,by simpa only [selectMatch,final] using ran⟩
  | false =>
    have condition : ready 19=[found] := by simp [ready,foundAt]
    cases found with
    | true =>
      have body := branchRead_executes (19:Fin 32) (skip 30) (pushBit 18 true)
        true [] ready ready 0 condition (skip_executes ready)
      have ran := branch_executes_false (20:Fin 32)
        (sequence (clear 19) (pushBit 19 true)) (branchRead 19 (skip 30) (pushBit 18 true))
        store ready [] 3 matchedAt body
      have final : selected store true false=ready := by
        simp only [selected,Bool.true_or,ite_true]
        have eq19 : Function.update store 20 [] 19=[true] := by simp [foundAt]
        rw [←eq19,Function.update_eq_self]
        simp [ready]
      exact ⟨4,by decide,by simpa only [selectMatch,final] using ran⟩
    | false =>
      have body := branchRead_executes (19:Fin 32) (skip 30) (pushBit 18 true)
        false [] ready (Function.update ready 18 (true::ready 18)) 1 condition
        (pushBit_executes (18:Fin 32) true ready)
      have ran := branch_executes_false (20:Fin 32)
        (sequence (clear 19) (pushBit 19 true)) (branchRead 19 (skip 30) (pushBit 18 true))
        store (Function.update ready 18 (true::ready 18)) [] 4 matchedAt body
      have final : selected store false false=Function.update ready 18 (true::ready 18) := by
        simp only [selected,Bool.false_or]
        have eq19 : Function.update store 20 [] 19=[false] := by simp [foundAt]
        rw [←eq19,Function.update_eq_self]
        simp [ready]
      exact ⟨5,by decide,by simpa only [selectMatch,final] using ran⟩
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.StackMachine.Routine
set_option backward.isDefEq.respectTransparency false
def copyReverse (extra : Nat) (w : Fin 4 ↪ Fin (extra+4)) : Routine (extra+2) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+1) (w 0) (w 2) (w 3)))
    (ofProgram (ListPrograms.reverseProgram (extra+2) (w 2) (w 1)))
theorem copyReverse_executes (extra : Nat) (w : Fin 4 ↪ Fin (extra+4))
    (store : Fin (extra+4) → List Bool) (e2 : store (w 2)=[]) (e3 : store (w 3)=[]) :
    Executes (copyReverse extra w) store (7*(store (w 0)).length+4)
      (Function.update store (w 1) ((store (w 0)).reverse++store (w 1))) := by
  have ne (i j : Fin 4) (different : i≠j) : w i≠w j := fun same => different (w.injective same)
  let copied := Function.update store (w 2) (store (w 0))
  have copying : Executes (ofProgram (ListPrograms.copyProgram (extra+1) (w 0) (w 2) (w 3))) store
      (5*(store (w 0)).length+2) copied := by
    simpa only [e2,List.append_nil,copied] using copy_executes (extra+1) (w 0) (w 2) (w 3)
      (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 2 3 (by decide)) store e3
  have reversing := reverse_executes (extra+2) (w 2) (w 1) (ne 2 1 (by decide)) copied
  have source : copied (w 2)=store (w 0) := by simp [copied]
  have target : copied (w 1)=store (w 1) := by simp [copied,w.injective.eq_iff]
  rw [source,target] at reversing
  have restored : Function.update (Function.update copied (w 2) []) (w 1)
      ((store (w 0)).reverse++store (w 1))=
      Function.update store (w 1) ((store (w 0)).reverse++store (w 1)) := by
    simp only [copied,Function.update_idem,←e2,Function.update_eq_self]
  rw [restored] at reversing
  convert copying.sequence reversing using 1 <;> first | rfl | omega
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def queryCopyRoles : Fin 4 ↪ Fin 96 := ⟨![82,83,86,89],by decide⟩
def emitQuery : Routine 94 := sequence (copyReverse 92 queryCopyRoles)
  (sequence (clear 84) (pushBit 84 true))
def selectInsertion : Routine 94 := branchRead 84 (clear 66)
  (branchRoutine 66 emitQuery (skip 94))
def selectedStore (store : Store 94) (inserted before : Bool) : Store 94 :=
  Function.update (Function.update (Function.update store 66 []) 84 [inserted || before])
    83 (if !inserted && before then (store 82).reverse++store 83 else store 83)
def selectionCost (store : Store 94) (inserted before : Bool) : Nat :=
  if inserted then 5 else if before then 7*(store 82).length+13 else 4
private theorem emitQuery_executes (store : Store 94)
    (openAt : store 84=[false]) (empty86 : store 86=[]) (empty89 : store 89=[]) :
    Executes emitQuery store (7*(store 82).length+9)
      (Function.update (Function.update store 83 ((store 82).reverse++store 83)) 84 [true]) := by
  have copy := copyReverse_executes 92 queryCopyRoles store empty86 empty89
  let copied := Function.update store 83 ((store 82).reverse++store 83)
  change Executes (copyReverse 92 queryCopyRoles) store (7*(store 82).length+4) copied at copy
  have erase := clear_executes (84:Fin 96) copied
  have oldFlag : copied 84=[false] := by simp [copied,openAt]
  rw [oldFlag,List.length_singleton] at erase
  let erased := Function.update copied 84 []
  have mark := pushBit_executes (84:Fin 96) true erased
  have nowEmpty : erased 84=[] := by simp [erased]
  rw [nowEmpty] at mark
  simpa only [emitQuery,copied,erased,Function.update_idem] using copy.sequence (erase.sequence mark)
theorem selectInsertion_executes (store : Store 94) (inserted before : Bool)
    (insertedAt : store 84=[inserted]) (compareAt : store 66=[before])
    (empty86 : store 86=[]) (empty89 : store 89=[]) :
    Executes selectInsertion store (selectionCost store inserted before) (selectedStore store inserted before) := by
  cases inserted with
  | true =>
    have erase := clear_executes (66:Fin 96) store
    rw [compareAt,List.length_singleton] at erase
    have final : Function.update store 66 []=selectedStore store true before := by
      funext r
      by_cases r66 : r=66 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;>
        simp [selectedStore,r66,r83,r84,insertedAt]
    rw [final] at erase
    exact branchRead_executes (84:Fin 96) (clear 66) (branchRoutine 66 emitQuery (skip 94)) true []
      store _ 2 insertedAt erase
  | false =>
    cases before with
    | false =>
      let consumed := Function.update store 66 []
      have final : consumed=selectedStore store false false := by
        funext r
        by_cases r66 : r=66 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;>
          simp [consumed,selectedStore,r66,r83,r84,insertedAt]
      have skipRun : Executes (skip 94) consumed 0 (selectedStore store false false) := final ▸ skip_executes consumed
      have chosen := branch_executes_false (66:Fin 96) emitQuery (skip 94) store _ [] 0 compareAt skipRun
      exact branchRead_executes (84:Fin 96) (clear 66) (branchRoutine 66 emitQuery (skip 94)) false []
        store _ 1 insertedAt chosen
    | true =>
      let consumed := Function.update store 66 []
      have emit := emitQuery_executes consumed (by simp [consumed,insertedAt])
        (by simp [consumed,empty86]) (by simp [consumed,empty89])
      have source : consumed 82=store 82 := by simp [consumed]
      rw [source] at emit
      have final : Function.update (Function.update consumed 83 ((store 82).reverse++consumed 83)) 84 [true]=
          selectedStore store false true := by
        funext r
        by_cases r66 : r=66 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;>
          simp [consumed,selectedStore,r66,r83,r84]
      rw [final] at emit
      have chosen := branch_executes_true (66:Fin 96) emitQuery (skip 94) store _ [] _ compareAt emit
      have selected := branchRead_executes (84:Fin 96) (clear 66) (branchRoutine 66 emitQuery (skip 94)) false []
        store _ _ insertedAt chosen
      convert selected using 1 <;> first | rfl | (simp [selectionCost];omega)
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
variable {registers : Nat}
theorem repeatPushBit_executes (counter output : Fin (registers+2)) (different : counter≠output)
    (bit : Bool) (store : Store registers) (bits : List Bool) (counted : store counter=bits) :
    Executes (forEach counter (pushBit output bit)) store (3*bits.length+1)
      (Function.update (Function.update store counter []) output
        (List.replicate bits.length bit++store output)) := by
  induction bits generalizing store with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty counter (pushBit output bit) store counted
    refine ⟨⟨1,store⟩,by simpa using ran,halted,?_⟩
    have cleared : Function.update store counter []=store := by rw [←counted,Function.update_eq_self]
    simp [cleared]
  | cons top bits ih =>
    let consumed := Function.update store counter bits
    have pushing := pushBit_executes output bit consumed
    have sameOutput : consumed output=store output := by simp [consumed,different.symm]
    rw [sameOutput] at pushing
    let middle := Function.update consumed output (bit::store output)
    obtain ⟨bodyFinish,bodyRun,bodyHalted,bodyStore⟩ := pushing
    obtain ⟨tailFinish,tailRun,tailHalted,tailStore⟩ := ih middle (by simp [middle,consumed,different])
    have iteration := repeat_iteration counter (pushBit output bit) store top bits counted 1 bodyFinish bodyRun bodyHalted
    have total : 3*(top::bits).length+1=3+(3*bits.length+1) := by simp;omega
    refine ⟨tailFinish,?_,tailHalted,?_⟩
    · rw [total,Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
    · apply tailStore.trans
      funext r
      by_cases atOutput : r=output
      · subst r
        simp [middle,consumed,List.replicate_succ',List.append_assoc]
      · by_cases atCounter : r=counter
        · subst r;simp [middle,consumed,different]
        · simp [middle,consumed,atOutput,atCounter]
end Counting.StackMachine.RealizabilityCheck
end


