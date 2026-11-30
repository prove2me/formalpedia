-- Prove2me | Definitions.hex_59.hex_ba.Def_ADDN_A07_050
-- name    : ADDN_A07_050
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:20:26.986357+00:00
-- url     : https://prove2.me/theorems/59bac7e6-19ba-5170-a0e5-380d912a4b73
-- title:
--   ADDN library part A07_050
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityRoundFile`, `Counting.StackRealizabilityRoundPrepare`, `Counting.StackRealizabilityRoundMasks`, `Counting.StackRealizabilityPointVisible`, `Counting.StackRealizabilityRoundPoint`, `Counting.StackRealizabilityRoundOutside`, `Counting.StackRealizabilityRoundIncidences`, `Counting.StackRealizabilityRoundGraph`, `Counting.StackRealizabilityRoundData`, `Counting.StackRealizabilityRoundCost`, `Counting.StackRealizabilityRoundBuild`, `Counting.StackRealizabilityRoundCleanup`, `Counting.StackRealizabilityRoundCheck`, `Counting.RealizabilityPointValuesSpec`, `Counting.RealizabilityRoundCheckSpec`, `Counting.StackRealizabilityRoundCorrectness`, `Counting.StackRealizabilityRoundItem` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A06_046`, `Definitions.Def_ADDN_A06_052`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_d6.hex_79.Def_ADDN_A06_046
import Definitions.hex_66.hex_37.Def_ADDN_A06_052

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine
def roundFile (data : Fin 20→List Bool) : Store 98 :=
  fun r => if inside : 80 ≤ r.val then data ⟨r.val-80,by omega⟩ else []
def roundContext : Fin 20 ↪ Fin 100 where
  toFun r := ⟨80+r.val,by omega⟩
  inj' := by
    intro a b same
    apply Fin.ext
    have equal := congrArg (fun r : Fin 100=>r.val) same
    change 80+a.val=80+b.val at equal
    omega
@[simp] theorem roundFile_context (data : Fin 20→List Bool) (r : Fin 20) :
    roundFile data (roundContext r)=data r := by simp [roundFile,roundContext]
theorem roundFile_update (data : Fin 20→List Bool) (r : Fin 20) (value : List Bool) :
    Function.update (roundFile data) (roundContext r) value=roundFile (Function.update data r value) := by
  funext i
  by_cases inside : 80 ≤ i.val
  · by_cases same : i=roundContext r
    · subst i;simp
    · have different : (⟨i.val-80,by omega⟩:Fin 20)≠r := by
        intro equal
        apply same
        apply Fin.ext
        have values := congrArg (fun r : Fin 20=>r.val) equal
        change i.val-80=r.val at values
        change i.val=80+r.val
        omega
      simp [roundFile,inside,same,different]
  · have different : i≠roundContext r := by
      intro equal
      have vals := congrArg (fun r : Fin 100=>r.val) equal
      change i.val=80+r.val at vals
      omega
    simp [roundFile,inside,different]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def roundPrepare : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 83 84 0))
  (sequence (DagValidation.incrementRoutine 97 0 84 2)
    (ofProgram (ListPrograms.copyProgram 97 80 86 0)))
theorem roundPrepare_executes (data : Fin 20→List Bool) (round : Nat)
    (roundAt : data 3=round.bits) (e4 : data 4=[]) (e6 : data 6=[]) :
    ∃ time ≤ 20*((data 0).length+round.size+1),
      Executes roundPrepare (roundFile data) time
        (roundFile (Function.update (Function.update data 4 (round+1).bits) 6 (data 0))) := by
  have copying := copy_executes 97 83 84 0 (by decide) (by decide) (by decide) (roundFile data)
    (by simp [roundFile])
  have inputAt : roundFile data 83=round.bits := by simpa [roundFile] using roundAt
  have targetAt : roundFile data 84=[] := by simpa [roundFile] using e4
  rw [inputAt,targetAt,List.append_nil] at copying
  let copied := Function.update (roundFile data) 84 round.bits
  obtain ⟨incrementTime,incrementBound,incrementing⟩ := DagValidation.increment_natural 97 0 84 2
    (by decide) (by decide) (by decide) copied (by simp [copied,roundFile])
    (by simp [copied,roundFile]) round (by simp [copied])
  let next := Function.update copied 84 (round+1).bits
  have sourceCopy := copy_executes 97 80 86 0 (by decide) (by decide) (by decide) next
    (by simp [next,copied,roundFile])
  have sourceAt : next 80=data 0 := by simp [next,copied,roundFile]
  have emptyAt : next 86=[] := by simp [next,copied,roundFile,e6]
  rw [sourceAt,emptyAt,List.append_nil] at sourceCopy
  have final : Function.update next 86 (data 0)=
      roundFile (Function.update (Function.update data 4 (round+1).bits) 6 (data 0)) := by
    simp only [next,copied,Function.update_idem]
    change Function.update (Function.update (roundFile data) (roundContext 4) (round+1).bits)
      (roundContext 6) (data 0)=_
    rw [roundFile_update,roundFile_update]
  rw [final] at sourceCopy
  have execution := copying.sequence (incrementing.sequence sourceCopy)
  simp only [Encoding.bits_length] at execution
  exact ⟨_,by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def roundMaskRoles : Fin 30 ↪ Fin 100 := ⟨![0,85,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,86,18,19,87,21,83,84,24,25,26,88,89,90],by decide⟩
def roundMasks : Routine 98 := mapRegisters roundMaskRoles maskSlots
def roundMasksData (data : Fin 20→List Bool) (nodes : List Executable.Node) (round : Nat) : Fin 20→List Bool :=
  Function.update (Function.update (Function.update (Function.update (Function.update data
    6 (Encoding.sequence Encoding.node nodes)) 7 (List.replicate (nodes.length+1) true))
    8 (nodes.map (fun node=>decide (node.level=round))++[false]))
    9 (nodes.map (fun node=>decide (node.level=round+1))++[false]))
    10 (nodes.map (fun node=>decide (0<node.degree))++[false])
theorem roundMasksFile (data : Fin 20→List Bool) (nodes : List Executable.Node) (round : Nat) :
    roundFile (roundMasksData data nodes round)=
      Function.update (Function.update (Function.update (Function.update (Function.update (roundFile data)
        86 (Encoding.sequence Encoding.node nodes)) 87 (List.replicate (nodes.length+1) true))
        88 (nodes.map (fun node=>decide (node.level=round))++[false]))
        89 (nodes.map (fun node=>decide (node.level=round+1))++[false]))
        90 (nodes.map (fun node=>decide (0<node.degree))++[false]) := by
  change _=Function.update (Function.update (Function.update (Function.update (Function.update (roundFile data)
        (roundContext 6) _) (roundContext 7) _) (roundContext 8) _) (roundContext 9) _) (roundContext 10) _
  rw [roundFile_update,roundFile_update,roundFile_update,roundFile_update,roundFile_update]
  rfl
theorem roundMasks_executes (data : Fin 20→List Bool) (nodes : List Executable.Node) (round : Nat)
    (accepted : Bool) (tail : List Bool) (status : data 5=accepted::tail)
    (input : data 6=(Encoding.list Encoding.node).encode nodes)
    (old : data 3=round.bits) (next : data 4=(round+1).bits)
    (e7 : data 7=[]) (e8 : data 8=[]) (e9 : data 9=[]) (e10 : data 10=[]) :
    ∃ time ≤ 12000*((data 6).length+round.size+(round+1).size+1)^5,
      Executes roundMasks (roundFile data) time (roundFile (roundMasksData data nodes round)) := by
  let localStore : Store 28 := roundFile data ∘ roundMaskRoles
  have work (r : Fin 30) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,roundFile,roundMaskRoles]
  obtain ⟨time,bound,run⟩ := maskSlots_executes localStore accepted tail
    (by simp [localStore,roundFile,roundMaskRoles,status]) work
    (by simp [localStore,roundFile,roundMaskRoles]) (by simp [localStore,roundFile,roundMaskRoles])
    (by simp [localStore,roundFile,roundMaskRoles,e7]) (by simp [localStore,roundFile,roundMaskRoles])
    (by simp [localStore,roundFile,roundMaskRoles]) (by simp [localStore,roundFile,roundMaskRoles])
    (by simp [localStore,roundFile,roundMaskRoles]) (by simp [localStore,roundFile,roundMaskRoles,e8])
    (by simp [localStore,roundFile,roundMaskRoles,e9]) (by simp [localStore,roundFile,roundMaskRoles,e10])
    nodes [] (by simp [localStore,roundFile,roundMaskRoles,input]) round (round+1)
    (by simp [localStore,roundFile,roundMaskRoles,old]) (by simp [localStore,roundFile,roundMaskRoles,next])
  refine ⟨time,by simpa [localStore,roundFile,roundMaskRoles] using bound,?_⟩
  apply relocate_executes_frame maskSlots roundMaskRoles (roundFile data) _ localStore _ time rfl _ _ run
  · intro r
    fin_cases r <;> simp [maskSlotsStore,localStore,roundFile,roundMaskRoles,roundMasksData]
  · intro r outside
    have n86 : r≠86 := by intro same;subst r;exact outside 17 rfl
    have n87 : r≠87 := by intro same;subst r;exact outside 20 rfl
    have n88 : r≠88 := by intro same;subst r;exact outside 27 rfl
    have n89 : r≠89 := by intro same;subst r;exact outside 28 rfl
    have n90 : r≠90 := by intro same;subst r;exact outside 29 rfl
    rw [roundMasksFile]
    simp [n86,n87,n88,n89,n90]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def pointVisibleRoles : Fin 36 ↪ Fin 60 where
  toFun r := if r=21 then 45 else ⟨r.val,by omega⟩
  inj' := by
    intro a b same
    by_cases a21 : a=21 <;> by_cases b21 : b=21
    · exact a21.trans b21.symm
    · subst a
      simp only [if_neg b21] at same
      have vals := congrArg (fun r : Fin 60=>r.val) same
      change 45=b.val at vals
      omega
    · subst b
      simp only [if_neg a21] at same
      have vals := congrArg (fun r : Fin 60=>r.val) same
      change a.val=45 at vals
      omega
    · simp only [if_neg a21,if_neg b21] at same
      exact Fin.ext (congrArg (fun r : Fin 60=>r.val) same)
def pointVisible : Routine 58 := mapRegisters pointVisibleRoles levelPreserved
theorem pointVisible_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length) (target : Nat) (accepted : Bool) (tail : List Bool)
    (data : Fin 18→List Bool) (empty : data 3=[]) :
    ∃ time ≤ 15000*(massInputSize nodes values+target.size)^5,
      Executes pointVisible (pointLoopStore nodes values target 0 (accepted::tail) data [] [] [] []) time
        (pointLoopStore nodes values target 0 (accepted::tail)
          (Function.update data 3 (levelRangeSum nodes target 0 values).bits) [] [] [] []) := by
  let start := pointLoopStore nodes values target 0 (accepted::tail) data [] [] [] []
  let localStore : Store 34 := start ∘ pointVisibleRoles
  have work (r : Fin 36) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles]
  obtain ⟨time,bound,run⟩ := levelPreserved_executes localStore accepted tail
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles]) work
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    nodes values length [] []
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    target 0
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles])
    (by simp [localStore,start,pointLoopStore,pointFile,pointLoopData,pointVisibleRoles,empty])
  simp only [Nat.zero_add] at run
  refine ⟨time,?_,?_⟩
  · simpa [localStore,start,pointLoopStore,pointFile,massFile,pointVisibleRoles,massInputSize,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using bound
  · apply relocate_executes_frame levelPreserved pointVisibleRoles start _ localStore _ time rfl _ _ run
    · intro r
      fin_cases r <;> simp [localStore,start,pointLoopStore,pointFile,massFile,pointLoopData,pointVisibleRoles]
    · intro r outside
      have not45 : r≠45 := by intro same;subst r;exact outside 21 rfl
      have output : Function.update (pointFile
          (massFile ((Encoding.list Encoding.node).encode nodes) ((Encoding.list Encoding.natural).encode values)
            target.bits [] (0:Nat).bits (accepted::tail) [] [] []) (pointLoopData data [] [] [] []))
          (pointExtraRoles 3) (levelRangeSum nodes target 0 values).bits =
          pointLoopStore nodes values target 0 (accepted::tail)
            (Function.update data 3 (levelRangeSum nodes target 0 values).bits) [] [] [] [] := by
        rw [pointFile_update_data]
        congr 1
        funext i
        fin_cases i <;> simp [pointLoopData]
      rw [←output]
      exact Function.update_of_ne not45 _ _
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
def roundPointRoles : Fin 60 ↪ Fin 100 := ⟨![0,85,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,84,23,24,25,26,27,28,29,30,31,32,33,80,81,36,37,38,39,40,41,42,43,82,96,46,47,91,92,50,51,88,87,54,55,56,57,58,59],by decide⟩
def roundPointData (data : Fin 20→List Bool) : Fin 18→List Bool := fun r =>
  if r=2 then data 2 else if r=3 then data 16 else if r=6 then data 11 else if r=7 then data 12
  else if r=10 then data 8 else if r=11 then data 7 else []
theorem roundPoint_store (data : Fin 20→List Bool) (nodes : List Executable.Node) (values : List Nat)
    (target : Nat) (status : List Bool)
    (input : data 0=(Encoding.list Encoding.node).encode nodes)
    (weights : data 1=(Encoding.list Encoding.natural).encode values)
    (level : data 4=target.bits) (statusAt : data 5=status) :
    roundFile data ∘ roundPointRoles=
      pointLoopStore nodes values target 0 status (roundPointData data) [] [] [] [] := by
  funext r
  fin_cases r <;> simp [roundFile,roundPointRoles,pointLoopStore,pointFile,massFile,pointLoopData,
    roundPointData,input,weights,level,statusAt]
def roundVisible : Routine 98 := mapRegisters roundPointRoles pointVisible
theorem roundVisible_executes (data : Fin 20→List Bool) (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length) (target : Nat) (accepted : Bool) (tail : List Bool)
    (input : data 0=(Encoding.list Encoding.node).encode nodes)
    (weights : data 1=(Encoding.list Encoding.natural).encode values)
    (level : data 4=target.bits) (status : data 5=accepted::tail) (empty : data 16=[]) :
    ∃ time ≤ 15000*(massInputSize nodes values+target.size)^5,
      Executes roundVisible (roundFile data) time
        (roundFile (Function.update data 16 (levelRangeSum nodes target 0 values).bits)) := by
  obtain ⟨time,bound,run⟩ := pointVisible_executes nodes values length target accepted tail
    (roundPointData data) (by simp [roundPointData,empty])
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame pointVisible roundPointRoles (roundFile data) _ _ _ time
    (roundPoint_store data nodes values target _ input weights level status) _ _ run
  · intro r
    fin_cases r <;> simp [roundFile,roundPointRoles,pointLoopStore,pointFile,massFile,pointLoopData,
      roundPointData,input,weights,level,status]
  · intro r outside
    have different : r≠96 := by intro same;subst r;exact outside 45 rfl
    rw [←roundFile_update]
    exact Function.update_of_ne different _ _
def roundPointTables : Routine 98 := mapRegisters roundPointRoles pointTables
def roundPointTablesData (data : Fin 20→List Bool) (nodes : List Executable.Node) (values : List Nat)
    (target order visible : Nat) (accepted : Bool) (tail : List Bool) : Fin 20→List Bool :=
  Function.update (Function.update (Function.update data 5
    ((accepted && pointRangeCheck nodes values (data 8) target order visible 0 (data 7).length)::tail))
    11 (leavingRangeValues nodes values target 0 (data 7).length))
    12 (deficitRangeValues nodes values target 0 (data 7).length)
theorem roundPointTablesFile (data : Fin 20→List Bool) (nodes : List Executable.Node) (values : List Nat)
    (target order visible : Nat) (accepted : Bool) (tail : List Bool) :
    roundFile (roundPointTablesData data nodes values target order visible accepted tail)=
      Function.update (Function.update (Function.update (roundFile data) 85
        ((accepted && pointRangeCheck nodes values (data 8) target order visible 0 (data 7).length)::tail))
        91 (leavingRangeValues nodes values target 0 (data 7).length))
        92 (deficitRangeValues nodes values target 0 (data 7).length) := by
  change _=Function.update (Function.update (Function.update (roundFile data) (roundContext 5) _)
    (roundContext 11) _) (roundContext 12) _
  rw [roundFile_update,roundFile_update,roundFile_update]
  rfl
theorem roundPointTables_executes (data : Fin 20→List Bool) (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length) (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (target order visible : Nat) (accepted : Bool) (tail : List Bool)
    (input : data 0=(Encoding.list Encoding.node).encode nodes)
    (weights : data 1=(Encoding.list Encoding.natural).encode values)
    (level : data 4=target.bits) (status : data 5=accepted::tail)
    (orderAt : data 2=order.bits) (visibleAt : data 16=visible.bits)
    (e11 : data 11=[]) (e12 : data 12=[]) :
    ∃ time ≤ 300000000*(massInputSize nodes values+target.size+order.size+visible.size+
        (data 8).length+2*(data 7).length+2)^16,
      Executes roundPointTables (roundFile data) time
        (roundFile (roundPointTablesData data nodes values target order visible accepted tail)) := by
  obtain ⟨time,bound,run⟩ := pointTables_executes nodes values length sorted target order visible
    accepted tail (roundPointData data) (by simp [roundPointData])
    (by simp [roundPointData,orderAt]) (by simp [roundPointData,visibleAt])
    (by simp [roundPointData,e11]) (by simp [roundPointData,e12]) (by simp [roundPointData])
  refine ⟨time,by simpa [pointTablesSize,roundPointData] using bound,?_⟩
  apply relocate_executes_frame pointTables roundPointRoles (roundFile data) _ _ _ time
    (roundPoint_store data nodes values target _ input weights level status) _ _ run
  · intro r
    fin_cases r <;> simp [roundFile,roundPointRoles,pointLoopStore,pointFile,massFile,pointLoopData,
      roundPointData,roundPointTablesData,input,weights,level]
  · intro r outside
    have n85 : r≠85 := by intro same;subst r;exact outside 1 rfl
    have n91 : r≠91 := by intro same;subst r;exact outside 48 rfl
    have n92 : r≠92 := by intro same;subst r;exact outside 49 rfl
    rw [roundPointTablesFile]
    simp [n85,n91,n92]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def roundOutsideRoles : Fin 9 ↪ Fin 100 := ⟨![82,96,87,93,0,2,3,4,5],by decide⟩
def roundOutside : Routine 98 := mapRegisters roundOutsideRoles outsideVector
theorem roundOutside_executes (data : Fin 20→List Bool) (order visible : Nat)
    (hn : data 2=order.bits) (hv : data 16=visible.bits) (empty : data 13=[]) :
    ∃ time ≤ 40*(order.size+visible.size+(data 7).length+1),
      Executes roundOutside (roundFile data) time
        (roundFile (Function.update data 13
          (List.replicate ((data 7).length-1) false++[decide (0<order-visible)]))) := by
  let localStore : Store 7 := roundFile data ∘ roundOutsideRoles
  obtain ⟨time,bound,run⟩ := outsideVector_executes localStore order visible
    (by simp [localStore,roundFile,roundOutsideRoles,hn])
    (by simp [localStore,roundFile,roundOutsideRoles,hv])
    (by simp [localStore,roundFile,roundOutsideRoles])
    (by simp [localStore,roundFile,roundOutsideRoles])
    (by simp [localStore,roundFile,roundOutsideRoles])
    (by simp [localStore,roundFile,roundOutsideRoles])
  refine ⟨time,by simpa [localStore,roundFile,roundOutsideRoles] using bound,?_⟩
  apply relocate_executes_frame outsideVector roundOutsideRoles (roundFile data) _ localStore _ time rfl _ _ run
  · intro r
    fin_cases r <;> simp [localStore,roundFile,roundOutsideRoles,empty]
  · intro r outside
    have different : r≠93 := by intro same;subst r;exact outside 3 rfl
    rw [←roundFile_update]
    exact Function.update_of_ne different _ _
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
def roundIncidenceRoles : Fin 46 ↪ Fin 100 := ⟨![95,94,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,85,86,36,37,38,39,40,41,78,43,44,45],by decide⟩
def roundIncidenceBody : Routine 98 := mapRegisters roundIncidenceRoles incidenceMatrix
def roundIncidenceData (data : Fin 20→List Bool) (nodes : List Executable.Node) : Fin 20→List Bool :=
  Function.update (Function.update data 14 (parentMatrixValues nodes)) 15 (incomingMatrixValues nodes)
theorem roundIncidenceFile (data : Fin 20→List Bool) (nodes : List Executable.Node) :
    roundFile (roundIncidenceData data nodes)=
      Function.update (Function.update (roundFile data) 94 (parentMatrixValues nodes)) 95 (incomingMatrixValues nodes) := by
  change _=Function.update (Function.update (roundFile data) (roundContext 14) _) (roundContext 15) _
  rw [roundFile_update,roundFile_update]
  rfl
theorem roundIncidenceBody_executes (data : Fin 20→List Bool) (nodes : List Executable.Node)
    (width : List Bool) (accepted : Bool) (tail : List Bool)
    (status : data 5=accepted::tail) (input : data 6=Encoding.sequence Encoding.node nodes)
    (counted : width.length=nodes.length) (e14 : data 14=[]) (e15 : data 15=[]) :
    ∃ time ≤ 40000*((data 6).length+width.length+2)^8,
      Executes roundIncidenceBody (Function.update (roundFile data) 78 width) time
        (Function.update (roundFile (roundIncidenceData data nodes)) 78 (false::width)) := by
  obtain ⟨time,bound,run⟩ := incidenceMatrix_executes nodes (data 6) width accepted tail []
    (by simp [input]) counted
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame incidenceMatrix roundIncidenceRoles _ _ _ _ time _ _ _ run
  · funext r
    fin_cases r <;> simp [roundFile,roundIncidenceRoles,incidenceTableFile,incidenceFile,status,e14,e15]
  · intro r
    fin_cases r <;> simp [roundFile,roundIncidenceRoles,incidenceTableFile,incidenceFile,roundIncidenceData,status]
  · intro r outside
    have n78 : r≠78 := by intro same;subst r;exact outside 42 rfl
    have n94 : r≠94 := by intro same;subst r;exact outside 1 rfl
    have n95 : r≠95 := by intro same;subst r;exact outside 0 rfl
    rw [roundIncidenceFile]
    simp [n78,n94,n95]
def roundIncidences : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 87 78 0))
  (sequence (discardBit 78) (sequence roundIncidenceBody (clear 78)))
theorem roundIncidences_executes (data : Fin 20→List Bool) (nodes : List Executable.Node)
    (accepted : Bool) (tail : List Bool) (status : data 5=accepted::tail)
    (input : data 6=Encoding.sequence Encoding.node nodes)
    (counted : (data 7).length=nodes.length+1) (e14 : data 14=[]) (e15 : data 15=[]) :
    ∃ time ≤ 50000*((data 6).length+(data 7).length+2)^8,
      Executes roundIncidences (roundFile data) time (roundFile (roundIncidenceData data nodes)) := by
  have copying := copy_executes 97 87 78 0 (by decide) (by decide) (by decide) (roundFile data)
    (by simp [roundFile])
  have sourceAt : roundFile data 87=data 7 := by simp [roundFile]
  have counterAt : roundFile data 78=[] := by simp [roundFile]
  rw [sourceAt,counterAt,List.append_nil] at copying
  let copied := Function.update (roundFile data) 78 (data 7)
  have discarding := discardBit_executes (78:Fin 100) copied
  have copiedAt : copied 78=data 7 := by simp [copied]
  rw [copiedAt] at discarding
  simp only [copied,Function.update_idem] at discarding
  obtain ⟨bodyTime,bodyBound,bodyRun⟩ := roundIncidenceBody_executes data nodes (data 7).tail accepted tail
    status input (by simp [counted]) e14 e15
  let completed := Function.update (roundFile (roundIncidenceData data nodes)) 78 (false::(data 7).tail)
  have clearing := clear_executes (78:Fin 100) completed
  have completedAt : completed 78=false::(data 7).tail := by simp [completed]
  rw [completedAt,List.length_cons,List.length_tail] at clearing
  have final : Function.update completed 78 []=roundFile (roundIncidenceData data nodes) := by
    simp [completed,roundFile]
  rw [final] at clearing
  let S := (data 6).length+(data 7).length+2
  have small : (data 6).length+(data 7).tail.length+2 ≤ S := by simp only [List.length_tail];dsimp only [S];omega
  have bodyLimit := bodyBound.trans (Nat.mul_le_mul_left 40000 (Nat.pow_le_pow_left small 8))
  have widthSmall : (data 7).length ≤ S := by dsimp only [S];omega
  have linear : S ≤ S^8 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^8 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have execution := copying.sequence (discarding.sequence (bodyRun.sequence clearing))
  exact ⟨_,by change _ ≤ 50000*S^8;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def roundGraphRoles : Fin 42 ↪ Fin 100 := ⟨![89,88,93,90,91,92,94,95,87,85,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],by decide⟩
def roundGraphTables (data : Fin 20→List Bool) : Fin 8→List Bool :=
  ![data 9,data 8,data 13,data 10,data 11,data 12,data 14,data 15]
def roundGraph : Routine 98 := mapRegisters roundGraphRoles graphCheckRoutine
theorem roundGraph_executes (data : Fin 20→List Bool) (accepted : Bool) (tail : List Bool)
    (status : data 5=accepted::tail) :
    ∃ time ≤ 30000000000*(graphSize (roundGraphTables data) (data 7))^12,
      Executes roundGraph (roundFile data) time
        (roundFile (Function.update data 5
          ((accepted && graphFieldsAnswer (roundGraphTables data) (data 7).length)::tail))) := by
  obtain ⟨time,bound,run⟩ := graphCheck_executes (roundGraphTables data) (data 7) accepted tail
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame graphCheckRoutine roundGraphRoles (roundFile data) _ _ _ time _ _ _ run
  · funext r
    fin_cases r <;> simp [roundFile,roundGraphRoles,graphFile,roundGraphTables,status]
  · intro r
    fin_cases r <;> simp [roundFile,roundGraphRoles,graphFile,roundGraphTables]
  · intro r outside
    have different : r≠85 := by intro same;subst r;exact outside 9 rfl
    rw [←roundFile_update]
    exact Function.update_of_ne different _ _
def roundGraphCompareRoles : Fin 6 ↪ Fin 100 := ⟨![82,0,2,3,4,5],by decide⟩
def roundGraphFlag : Routine 98 := sequence (pushBit 0 true)
  (sequence (differencePositive 94 roundGraphCompareRoles) (clear 0))
theorem roundGraphFlag_executes (data : Fin 20→List Bool) (order : Nat) (encoded : data 2=order.bits) :
    ∃ time ≤ 30*(order.size+1),
      Executes roundGraphFlag (roundFile data) time
        (Function.update (roundFile data) 2 [decide (1<order)]) := by
  have pushing := pushBit_executes (0:Fin 100) true (roundFile data)
  have empty0 : roundFile data 0=[] := by simp [roundFile]
  rw [empty0] at pushing
  let ready := Function.update (roundFile data) 0 [true]
  have comparing := differencePositive_executes 94 roundGraphCompareRoles ready order 1
    (by simp [ready,roundFile,roundGraphCompareRoles,encoded])
    (by simp [ready,roundGraphCompareRoles])
    (by simp [ready,roundFile,roundGraphCompareRoles])
    (by simp [ready,roundFile,roundGraphCompareRoles])
    (by simp [ready,roundFile,roundGraphCompareRoles])
  have positive : (0<order-1) ↔ 1<order := by omega
  have outAt : ready (roundGraphCompareRoles 2)=[] := by simp [ready,roundFile,roundGraphCompareRoles]
  simp only [positive,outAt] at comparing
  let flagged := Function.update ready 2 [decide (1<order)]
  have clearing := clear_executes (0:Fin 100) flagged
  have at0 : flagged 0=[true] := by simp [flagged,ready]
  rw [at0] at clearing
  have final : Function.update flagged 0 []=Function.update (roundFile data) 2 [decide (1<order)] := by
    simp [flagged,ready,Function.update_comm (by decide : (0:Fin 100)≠2),empty0]
  rw [final] at clearing
  have compareBound := Binary.preservingCompareCost_le order.bits (1:Nat).bits
  simp only [Encoding.bits_length] at compareBound
  have execution := pushing.sequence (comparing.sequence clearing)
  exact ⟨_,by norm_num at compareBound ⊢;omega,execution⟩
def roundConditionalGraph : Routine 98 := sequence roundGraphFlag (branchRoutine 2 roundGraph (skip 98))
theorem roundConditionalGraph_executes (data : Fin 20→List Bool) (order : Nat) (accepted : Bool)
    (tail : List Bool) (encoded : data 2=order.bits) (status : data 5=accepted::tail) :
    ∃ time ≤ 30000000000*(graphSize (roundGraphTables data) (data 7))^12+30*(order.size+1)+2,
      Executes roundConditionalGraph (roundFile data) time
        (roundFile (Function.update data 5
          ((accepted && (if 1<order then graphFieldsAnswer (roundGraphTables data) (data 7).length else true))::tail))) := by
  obtain ⟨flagTime,flagBound,flagRun⟩ := roundGraphFlag_executes data order encoded
  let ready := Function.update (roundFile data) 2 [decide (1<order)]
  have restored : Function.update ready 2 []=roundFile data := by
    simp [ready,roundFile]
  by_cases positive : 1<order
  · obtain ⟨graphTime,graphBound,graphRun⟩ := roundGraph_executes data accepted tail status
    have branched := branch_executes_true (2:Fin 100) roundGraph (skip 98) ready _ [] graphTime
      (by simp [ready,positive]) (by rw [restored];exact graphRun)
    have execution := flagRun.sequence branched
    simp only [if_pos positive]
    exact ⟨_,by omega,execution⟩
  · have branched := branch_executes_false (2:Fin 100) roundGraph (skip 98) ready (roundFile data) [] 0
      (by simp [ready,positive]) (by rw [restored];exact skip_executes _)
    have final : roundFile (Function.update data 5
        ((accepted && (if 1<order then graphFieldsAnswer (roundGraphTables data) (data 7).length else true))::tail))=
        roundFile data := by simp [positive,←status]
    rw [final]
    exact ⟨_,by omega,flagRun.sequence branched⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine
def roundInputData (nodes : List Executable.Node) (values : List Nat) (order round : Nat)
    (status : List Bool) (extra : Fin 3→List Bool) : Fin 20→List Bool := fun r =>
  if r=0 then (Encoding.list Encoding.node).encode nodes else
  if r=1 then (Encoding.list Encoding.natural).encode values else
  if r=2 then order.bits else if r=3 then round.bits else if r=5 then status else
  if large : 17≤ r.val then extra ⟨r.val-17,by omega⟩ else []
def roundVisibleValue (nodes : List Executable.Node) (values : List Nat) (round : Nat) : Nat :=
  levelRangeSum nodes (round+1) 0 values
def roundNumericValue (nodes : List Executable.Node) (values : List Nat) (order round : Nat) : Bool :=
  pointRangeCheck nodes values (nodes.map (fun node=>decide (node.level=round))++[false])
    (round+1) order (roundVisibleValue nodes values round) 0 (nodes.length+1)
def roundComputedTables (nodes : List Executable.Node) (values : List Nat) (order round : Nat) : Fin 8→List Bool := ![
  nodes.map (fun node=>decide (node.level=round+1))++[false],
  nodes.map (fun node=>decide (node.level=round))++[false],
  List.replicate nodes.length false++[decide (0<order-roundVisibleValue nodes values round)],
  nodes.map (fun node=>decide (0<node.degree))++[false],
  leavingRangeValues nodes values (round+1) 0 (nodes.length+1),
  deficitRangeValues nodes values (round+1) 0 (nodes.length+1),
  parentMatrixValues nodes,incomingMatrixValues nodes]
def roundComputedCheck (nodes : List Executable.Node) (values : List Nat) (order round : Nat) : Bool :=
  roundNumericValue nodes values order round &&
    (if 1<order then graphFieldsAnswer (roundComputedTables nodes values order round) (nodes.length+1) else true)
def roundComputedData (nodes : List Executable.Node) (values : List Nat) (order round : Nat)
    (status : List Bool) (extra : Fin 3→List Bool) : Fin 20→List Bool := fun r =>
  if r=4 then (round+1).bits else if r=6 then Encoding.sequence Encoding.node nodes else
  if r=7 then List.replicate (nodes.length+1) true else
  if r=8 then roundComputedTables nodes values order round 1 else
  if r=9 then roundComputedTables nodes values order round 0 else
  if r=10 then roundComputedTables nodes values order round 3 else
  if r=11 then roundComputedTables nodes values order round 4 else
  if r=12 then roundComputedTables nodes values order round 5 else
  if r=13 then roundComputedTables nodes values order round 2 else
  if r=14 then roundComputedTables nodes values order round 6 else
  if r=15 then roundComputedTables nodes values order round 7 else
  if r=16 then (roundVisibleValue nodes values round).bits else
    roundInputData nodes values order round status extra r
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def roundSize (nodes : List Executable.Node) (values : List Nat) (order round : Nat) : Nat :=
  massInputSize nodes values+order.size+round.size+nodes.length+4
theorem roundSize_positive (nodes : List Executable.Node) (values : List Nat) (order round : Nat) :
    1 ≤ roundSize nodes values order round := by unfold roundSize;omega
theorem roundVisibleValue_size (nodes : List Executable.Node) (values : List Nat) (round : Nat) :
    (roundVisibleValue nodes values round).size ≤ massInputSize nodes values := by
  have bounded := levelRangeSum_size nodes (round+1) 0 0 values
  simp only [Nat.zero_add,Nat.size_zero] at bounded
  have sequenceSmall : (Encoding.sequence Encoding.natural values).length ≤ massInputSize nodes values := by
    change _ ≤ ((Encoding.list Encoding.node).encode nodes).length+
      (Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values).length+1
    simp only [List.length_append]
    omega
  exact bounded.trans sequenceSmall
theorem roundComputedTables_size (nodes : List Executable.Node) (values : List Nat) (order round : Nat)
    (width : List Bool) (counted : width.length=nodes.length+1) :
    graphSize (roundComputedTables nodes values order round) width=
      7*(nodes.length+1)+2*(nodes.length+1)^2+1 := by
  simp [graphSize,roundComputedTables,counted]
  ring
theorem roundMasks_scale (size : Nat) :
    12000*(2*size)^5=384000*size^5 := by ring
theorem roundPoint_scale (size : Nat) :
    300000000*(4*size)^16=1288490188800000000*size^16 := by ring
theorem roundGraph_scale (size : Nat) :
    30000000000*(10*size^2)^12=30000000000000000000000*size^24 := by ring
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def roundBuild : Routine 98 := sequence roundPrepare
  (sequence roundMasks (sequence roundVisible
    (sequence roundPointTables (sequence roundOutside roundIncidences))))
theorem roundBuild_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (order round : Nat) (accepted : Bool) (tail : List Bool) (extra : Fin 3→List Bool) :
    ∃ time ≤ 100000000000000000000*(roundSize nodes values order round)^16,
      Executes roundBuild (roundFile (roundInputData nodes values order round (accepted::tail) extra)) time
        (roundFile (roundComputedData nodes values order round
          ((accepted && roundNumericValue nodes values order round)::tail) extra)) := by
  let d0 := roundInputData nodes values order round (accepted::tail) extra
  obtain ⟨t0,b0,r0⟩ := roundPrepare_executes d0 round
    (by simp [d0,roundInputData]) (by simp [d0,roundInputData]) (by simp [d0,roundInputData])
  let d1 := Function.update (Function.update d0 4 (round+1).bits) 6 (d0 0)
  obtain ⟨t1,b1,r1⟩ := roundMasks_executes d1 nodes round accepted tail
    (by simp [d1,d0,roundInputData]) (by simp [d1,d0,roundInputData])
    (by simp [d1,d0,roundInputData]) (by simp [d1])
    (by simp [d1,d0,roundInputData]) (by simp [d1,d0,roundInputData])
    (by simp [d1,d0,roundInputData]) (by simp [d1,d0,roundInputData])
  let d2 := roundMasksData d1 nodes round
  obtain ⟨t2,b2,r2⟩ := roundVisible_executes d2 nodes values length (round+1) accepted tail
    (by simp [d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d2,d1,roundMasksData]) (by simp [d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d2,d1,d0,roundMasksData,roundInputData])
  let visible := roundVisibleValue nodes values round
  let d3 := Function.update d2 16 visible.bits
  obtain ⟨t3,b3,r3⟩ := roundPointTables_executes d3 nodes values length sorted (round+1) order visible accepted tail
    (by simp [d3,d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d3,d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d3,d2,d1,roundMasksData]) (by simp [d3,d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d3,d2,d1,d0,roundMasksData,roundInputData]) (by simp [d3])
    (by simp [d3,d2,d1,d0,roundMasksData,roundInputData])
    (by simp [d3,d2,d1,d0,roundMasksData,roundInputData])
  let d4 := roundPointTablesData d3 nodes values (round+1) order visible accepted tail
  obtain ⟨t4,b4,r4⟩ := roundOutside_executes d4 order visible
    (by simp [d4,d3,d2,d1,d0,roundPointTablesData,roundMasksData,roundInputData])
    (by simp [d4,d3,roundPointTablesData])
    (by simp [d4,d3,d2,d1,d0,roundPointTablesData,roundMasksData,roundInputData])
  let d5 := Function.update d4 13 (List.replicate ((d4 7).length-1) false++[decide (0<order-visible)])
  obtain ⟨t5,b5,r5⟩ := roundIncidences_executes d5 nodes
    (accepted && roundNumericValue nodes values order round) tail
    (by simp [d5,d4,d3,d2,roundPointTablesData,roundMasksData,roundNumericValue,visible])
    (by simp [d5,d4,d3,d2,roundPointTablesData,roundMasksData])
    (by simp [d5,d4,d3,d2,roundPointTablesData,roundMasksData])
    (by simp [d5,d4,d3,d2,d1,d0,roundPointTablesData,roundMasksData,roundInputData])
    (by simp [d5,d4,d3,d2,d1,d0,roundPointTablesData,roundMasksData,roundInputData])
  have final : roundIncidenceData d5 nodes=roundComputedData nodes values order round
      ((accepted && roundNumericValue nodes values order round)::tail) extra := by
    funext i
    fin_cases i <;> simp [roundIncidenceData,d5,d4,d3,d2,d1,d0,roundComputedData,roundComputedTables,
      roundPointTablesData,roundMasksData,roundInputData,roundNumericValue,visible]
  rw [final] at r5
  simp [d0,roundInputData] at b0
  simp [d1,d0,roundInputData] at b1
  simp [d3,d2,roundMasksData] at b3
  simp [d4,d3,d2,roundPointTablesData,roundMasksData] at b4
  simp [d5,d4,d3,d2,roundPointTablesData,roundMasksData] at b5
  let S := roundSize nodes values order round
  have positive : 1 ≤ S := roundSize_positive nodes values order round
  have visibleSize := roundVisibleValue_size nodes values round
  have successorSize : (round+1).size ≤ round.size+1 :=
    (Nat.size_le_size (Nat.succ_le_of_lt (Nat.lt_size_self round))).trans_eq Nat.size_pow
  have nodeSequence : (Encoding.sequence Encoding.node nodes).length ≤
      ((Encoding.list Encoding.node).encode nodes).length := by
    change _ ≤ (Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes).length
    simp only [List.length_append];omega
  have prepLimit : t0 ≤ 20*S := b0.trans (by dsimp only [S,roundSize,massInputSize];omega)
  have masksBase : ((Encoding.list Encoding.node).encode nodes).length+round.size+(round+1).size+1 ≤ 2*S := by
    dsimp only [S,roundSize,massInputSize];omega
  have masksLimit : t1 ≤ 384000*S^5 := by
    have raw := b1.trans (Nat.mul_le_mul_left 12000 (Nat.pow_le_pow_left masksBase 5))
    exact raw.trans_eq (roundMasks_scale S)
  have visibleBase : massInputSize nodes values+(round+1).size ≤ S := by dsimp only [S,roundSize];omega
  have visibleLimit : t2 ≤ 15000*S^5 := b2.trans
    (Nat.mul_le_mul_left 15000 (Nat.pow_le_pow_left visibleBase 5))
  have pointBase : massInputSize nodes values+(round+1).size+order.size+visible.size+
      (nodes.length+1)+2*(nodes.length+1)+2 ≤ 4*S := by
    change visible.size ≤ massInputSize nodes values at visibleSize
    dsimp only [S,roundSize];omega
  have pointLimit : t3 ≤ 1288490188800000000*S^16 := by
    have raw := b3.trans (Nat.mul_le_mul_left 300000000 (Nat.pow_le_pow_left pointBase 16))
    exact raw.trans_eq (roundPoint_scale S)
  have outsideLimit : t4 ≤ 80*S := by
    change visible.size ≤ massInputSize nodes values at visibleSize
    apply b4.trans
    dsimp only [S,roundSize]
    omega
  have incidenceBase : (Encoding.sequence Encoding.node nodes).length+(nodes.length+1)+2 ≤ S := by
    dsimp only [S,roundSize,massInputSize];omega
  have incidenceLimit : t5 ≤ 50000*S^8 := b5.trans
    (Nat.mul_le_mul_left 50000 (Nat.pow_le_pow_left incidenceBase 8))
  have linear : S ≤ S^16 := Nat.le_self_pow (by decide) _
  have fifth : S^5 ≤ S^16 := Nat.pow_le_pow_right positive (by decide)
  have eighth : S^8 ≤ S^16 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ S^16 := Nat.one_le_pow _ _ positive
  have execution := r0.sequence (r1.sequence (r2.sequence (r3.sequence (r4.sequence r5))))
  exact ⟨_,by change _ ≤ 100000000000000000000*S^16;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
theorem clearSelected_executes {registers : Nat} (selected : List (Fin (registers+2)))
    (store : Store registers) (bound : Nat)
    (bounded : ∀r∈selected,(store r).length ≤ bound) :
    ∃ time ≤ selected.length*(bound+2),
      Executes (clearRegisters selected) store time (clearedStore selected store) := by
  induction selected generalizing store with
  | nil => exact ⟨0,by simp,skip_executes store⟩
  | cons r rest ih =>
    have clearing := clear_executes r store
    have tailBound (i : Fin (registers+2)) (member : i∈rest) :
        (Function.update store r [] i).length ≤ bound := by
      by_cases same : i=r
      · simp [same]
      · simpa [same] using bounded i (by simp [member])
    obtain ⟨time,timeBound,tailRun⟩ := ih (Function.update store r []) tailBound
    have final : clearedStore rest (Function.update store r [])=clearedStore (r::rest) store := by
      funext i
      by_cases same : i=r <;> by_cases member : i∈rest <;> simp [clearedStore,same,member]
    rw [final] at tailRun
    have headBound := bounded r (by simp)
    exact ⟨_,by simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega,clearing.sequence tailRun⟩
def roundWork : List (Fin 100) := [84,86,87,88,89,90,91,92,93,94,95,96]
def roundCleanup : Routine 98 := clearRegisters roundWork
theorem roundCleanup_executes (nodes : List Executable.Node) (values : List Nat) (order round : Nat)
    (status : List Bool) (extra : Fin 3→List Bool) :
    ∃ time ≤ 12*((roundSize nodes values order round)^2+2),
      Executes roundCleanup (roundFile (roundComputedData nodes values order round status extra)) time
        (roundFile (roundInputData nodes values order round status extra)) := by
  let S := roundSize nodes values order round
  have positive : 1 ≤ S := roundSize_positive nodes values order round
  have linear : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have nodeWord : ((Encoding.list Encoding.node).encode nodes).length ≤ S := by
    dsimp only [S,roundSize,massInputSize];omega
  have nodeSequence : (Encoding.sequence Encoding.node nodes).length ≤ S := by
    have smaller : (Encoding.sequence Encoding.node nodes).length ≤ ((Encoding.list Encoding.node).encode nodes).length := by
      change _ ≤ (Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes).length
      simp only [List.length_append];omega
    exact smaller.trans nodeWord
  have widthSmall : nodes.length+1 ≤ S := by dsimp only [S,roundSize];omega
  have matrixSmall : (nodes.length+1)^2 ≤ S^2 := Nat.pow_le_pow_left widthSmall 2
  have successorSize : (round+1).size ≤ S := by
    have bounded : (round+1).size ≤ round.size+1 :=
      (Nat.size_le_size (Nat.succ_le_of_lt (Nat.lt_size_self round))).trans_eq Nat.size_pow
    dsimp only [S,roundSize];omega
  have visibleSmall : (roundVisibleValue nodes values round).size ≤ S :=
    (roundVisibleValue_size nodes values round).trans (by dsimp only [S,roundSize];omega)
  have bounded (r : Fin 100) (member : r∈roundWork) :
      (roundFile (roundComputedData nodes values order round status extra) r).length ≤ S^2 := by
    simp [roundWork] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [roundFile,roundComputedData,roundComputedTables,Encoding.bits_length]
    all_goals omega
  obtain ⟨time,bound,run⟩ := clearSelected_executes roundWork
    (roundFile (roundComputedData nodes values order round status extra)) (S^2) bounded
  have final : clearedStore roundWork (roundFile (roundComputedData nodes values order round status extra))=
      roundFile (roundInputData nodes values order round status extra) := by
    funext r
    fin_cases r <;> simp [clearedStore,roundWork,roundFile,roundComputedData,roundInputData]
  rw [final] at run
  exact ⟨time,by simpa [roundWork] using bound,run⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
def roundCheck : Routine 98 := sequence roundBuild (sequence roundConditionalGraph roundCleanup)
theorem roundCheck_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (order round : Nat) (accepted : Bool) (tail : List Bool) (extra : Fin 3→List Bool) :
    ∃ time ≤ 1000000000000000000000000*(roundSize nodes values order round)^24,
      Executes roundCheck (roundFile (roundInputData nodes values order round (accepted::tail) extra)) time
        (roundFile (roundInputData nodes values order round
          ((accepted && roundComputedCheck nodes values order round)::tail) extra)) := by
  obtain ⟨buildTime,buildBound,building⟩ := roundBuild_executes nodes values length sorted order round accepted tail extra
  let arithmetic := accepted && roundNumericValue nodes values order round
  let built := roundComputedData nodes values order round (arithmetic::tail) extra
  obtain ⟨graphTime,graphBound,graphRun⟩ := roundConditionalGraph_executes built order arithmetic tail
    (by simp [built,roundComputedData,roundInputData])
    (by simp [built,roundComputedData,roundInputData])
  have tables : roundGraphTables built=roundComputedTables nodes values order round := by
    funext r
    fin_cases r <;> simp [roundGraphTables,built,roundComputedData,roundComputedTables]
  have width : built 7=List.replicate (nodes.length+1) true := by simp [built,roundComputedData]
  rw [tables,width,List.length_replicate] at graphRun
  have final : Function.update built 5
      ((arithmetic && (if 1<order then graphFieldsAnswer (roundComputedTables nodes values order round)
        (nodes.length+1) else true))::tail)=
      roundComputedData nodes values order round
        ((accepted && roundComputedCheck nodes values order round)::tail) extra := by
    funext r
    fin_cases r <;> simp [built,roundComputedData,roundInputData,arithmetic,roundComputedCheck,Bool.and_assoc]
  rw [final] at graphRun
  obtain ⟨clearTime,clearBound,clearing⟩ := roundCleanup_executes nodes values order round
    ((accepted && roundComputedCheck nodes values order round)::tail) extra
  rw [tables,width,roundComputedTables_size nodes values order round _ (by simp)] at graphBound
  let S := roundSize nodes values order round
  change buildTime ≤ 100000000000000000000*S^16 at buildBound
  change clearTime ≤ 12*(S^2+2) at clearBound
  have positive : 1 ≤ S := roundSize_positive nodes values order round
  have widthSmall : nodes.length+1 ≤ S := by dsimp only [S,roundSize];omega
  have widthSquare : (nodes.length+1)^2 ≤ S^2 := Nat.pow_le_pow_left widthSmall 2
  have linearSquare : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have oneSquare : 1 ≤ S^2 := Nat.one_le_pow _ _ positive
  have graphBase : 7*(nodes.length+1)+2*(nodes.length+1)^2+1 ≤ 10*S^2 := by omega
  have graphLimit : graphTime ≤ 30000000000000000000000*S^24+30*(order.size+1)+2 := by
    have lifted := Nat.mul_le_mul_left 30000000000 (Nat.pow_le_pow_left graphBase 12)
    have raw := graphBound.trans (Nat.add_le_add_right (Nat.add_le_add_right lifted _) _)
    simpa only [roundGraph_scale] using raw
  have linear : S ≤ S^24 := Nat.le_self_pow (by decide) _
  have square : S^2 ≤ S^24 := Nat.pow_le_pow_right positive (by decide)
  have sixteenth : S^16 ≤ S^24 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ S^24 := Nat.one_le_pow _ _ positive
  have orderSmall : order.size+1 ≤ S := by dsimp only [S,roundSize];omega
  have execution := building.sequence (graphRun.sequence clearing)
  exact ⟨_,by change _ ≤ 1000000000000000000000000*S^24;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open RealizabilityVerifier RealizabilityVerifier.CompactGraph
set_option backward.isDefEq.respectTransparency false
theorem leavingRangeValues_ofFn (nodes : List Executable.Node) (values : List Nat)
    (target start count : Nat) :
    leavingRangeValues nodes values target start count=List.ofFn (fun j : Fin count=>
      decide (0<values[start+j.val]?.getD 0-childRangeSum nodes target (start+j.val) 0 values)) := by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>
    rw [leavingRangeValues,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext j
    rw [show start+1+j.val=start+(j.val+1) by omega]
theorem deficitRangeValues_ofFn (nodes : List Executable.Node) (values : List Nat)
    (target start count : Nat) :
    deficitRangeValues nodes values target start count=List.ofFn (fun j : Fin count=>
      decide (demandRangeSum nodes target (start+j.val) 0 values<
        supplyRangeSum nodes target (start+j.val) 0 values)) := by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>
    rw [deficitRangeValues,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext j
    rw [show start+1+j.val=start+(j.val+1) by omega]
theorem leavingRangeValues_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (length : weights.size=vista.nodes.size) (r : Nat) :
    leavingRangeValues vista.nodes.toList weights.toList (r+1) 0 (vista.nodes.size+1)=
      vectorBits (actualFields N vista weights r).leavingPositive := by
  rw [leavingRangeValues_ofFn,vectorBits]
  apply congrArg List.ofFn
  funext j
  simp [childRangeSum_vista vista weights r j.val length,actualFields,leaving,weight]
theorem deficitRangeValues_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) (r : Nat) :
    deficitRangeValues vista.nodes.toList weights.toList (r+1) 0 (vista.nodes.size+1)=
      vectorBits (actualFields N vista weights r).deficitPositive := by
  rw [deficitRangeValues_ofFn,vectorBits]
  apply congrArg List.ofFn
  funext j
  simp only [Nat.zero_add,supplyRangeSum_vista vista weights r j.val length,
    demandRangeSum_vista vista weights r j.val length (mass_sorted_of_valid vista valid),actualFields]
theorem pointRangeCheck_iff (nodes : List Executable.Node) (values : List Nat) (masks : List Bool)
    (target order visible start count : Nat) :
    pointRangeCheck nodes values masks target order visible start count=true ↔
      ∀ j : Fin count,BitGraph.bitAt masks (start+j.val)=true →
        roundBoundsCheck (childRangeSum nodes target (start+j.val) 0 values) (values[start+j.val]?.getD 0)
          (supplyRangeSum nodes target (start+j.val) 0 values)
          (demandRangeSum nodes target (start+j.val) 0 values) visible order=true := by
  induction count generalizing start with
  | zero=>simp [pointRangeCheck]
  | succ count ih=>
    rw [pointRangeCheck,Bool.and_eq_true,ih,Fin.forall_fin_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have head (condition check : Bool) : (if condition then check else true)=true ↔
        condition=true → check=true := by cases condition <;> simp
    rw [head]
    apply and_congr Iff.rfl
    apply forall_congr'
    intro j
    rw [show start+1+j.val=start+(j.val+1) by omega]
theorem pointRangeCheck_levels (N : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) (r : Nat) :
    pointRangeCheck vista.nodes.toList weights.toList (vectorBits (actualFields N vista weights r).isOld)
      (r+1) N (((Executable.levelNodes vista (r+1)).map (weight weights)).sum) 0 (vista.nodes.size+1)=true ↔
      ∀ u : LevelIndex vista r,
        roundBoundsCheck (childCount vista weights r u.val.val) (weight weights u.val.val)
          (supply vista weights r u.val.val) (demand vista weights r u.val.val)
          (((Executable.levelNodes vista (r+1)).map (weight weights)).sum) N=true := by
  rw [pointRangeCheck_iff]
  simp only [Nat.zero_add]
  constructor
  · intro checked u
    let j : Fin (vista.nodes.size+1) := ⟨u.val.val,by have := u.val.isLt;omega⟩
    have old : BitGraph.bitAt (vectorBits (actualFields N vista weights r).isOld) j.val=true := by
      rw [bitAt_vectorBits]
      simp [actualFields,isOld,j,u.property,u.val.isLt]
    have result := checked j old
    simpa [j,childRangeSum_vista vista weights r u.val.val length,
      supplyRangeSum_vista vista weights r u.val.val length,
      demandRangeSum_vista vista weights r u.val.val length (mass_sorted_of_valid vista valid),weight] using result
  · intro checked j old
    rw [bitAt_vectorBits] at old
    have member : j.val<vista.nodes.size ∧ (vista.node j.val).level=r := by
      simpa only [actualFields,isOld,decide_eq_true_eq] using old
    let u : LevelIndex vista r := ⟨⟨j.val,member.1⟩,member.2⟩
    have result := checked u
    simpa [u,childRangeSum_vista vista weights r j.val length,
      supplyRangeSum_vista vista weights r j.val length,
      demandRangeSum_vista vista weights r j.val length (mass_sorted_of_valid vista valid),weight] using result
theorem pointRangeCheck_verifier_component (N : Nat) (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) (r : Nat) :
    pointRangeCheck vista.nodes.toList weights.toList (vectorBits (actualFields N vista weights r).isOld)
      (r+1) N (((Executable.levelNodes vista (r+1)).map (weight weights)).sum) 0 (vista.nodes.size+1)=true ↔
      (∀ u : LevelIndex vista r,childCount vista weights r u.val.val ≤ weight weights u.val.val) ∧
      (hidden N vista weights r=0 → ∀ u : LevelIndex vista r,
        supply vista weights r u.val.val=demand vista weights r u.val.val) ∧
      (0<hidden N vista weights r → ∀ u : LevelIndex vista r,leaving vista weights r u.val.val=0 →
        demand vista weights r u.val.val ≤ supply vista weights r u.val.val) := by
  rw [pointRangeCheck_levels N vista weights valid length r]
  simp only [roundBoundsCheck_verifier_component,decide_eq_true_eq]
  constructor
  · intro checked
    exact ⟨fun u=>(checked u).1,fun full u=>(checked u).2.1 full,
      fun positiveHidden u=>(checked u).2.2 positiveHidden⟩
  · rintro ⟨refinement,full,positiveHidden⟩ u
    exact ⟨refinement u,fun h=>full h u,fun h=>positiveHidden h u⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open RealizabilityVerifier RealizabilityVerifier.CompactGraph
def checkedRound (vista : Executable.Vista) (weights : Array Nat) (N r : Nat) : Bool :=
  pointRangeCheck vista.nodes.toList weights.toList (vectorBits (actualFields N vista weights r).isOld)
    (r+1) N (((Executable.levelNodes vista (r+1)).map (weight weights)).sum) 0 (vista.nodes.size+1) &&
    (if 1<N then connectedCheck (roundArc N vista weights r) else true)
theorem checkedRound_iff (vista : Executable.Vista) (weights : Array Nat) (N r : Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) :
    checkedRound vista weights N r=true ↔
      (∀ u : LevelIndex vista r,childCount vista weights r u.val.val ≤ weight weights u.val.val) ∧
      (hidden N vista weights r=0 → ∀ u : LevelIndex vista r,
        supply vista weights r u.val.val=demand vista weights r u.val.val) ∧
      (0<hidden N vista weights r → ∀ u : LevelIndex vista r,leaving vista weights r u.val.val=0 →
        demand vista weights r u.val.val ≤ supply vista weights r u.val.val) ∧
      (1<N → connectedCheck (roundArc N vista weights r)=true) := by
  unfold checkedRound
  rw [Bool.and_eq_true,pointRangeCheck_verifier_component N vista weights valid length r]
  by_cases nontrivial : 1<N <;> simp [nontrivial,and_assoc]
def checkedRounds (vista : Executable.Vista) (weights : Array Nat) (N : Nat) : Bool :=
  (List.range (vista.node vista.bottom).level).all (checkedRound vista weights N)
theorem checkedRounds_range' (vista : Executable.Vista) (weights : Array Nat) (N : Nat) :
    (List.range' 0 (vista.node vista.bottom).level).all (checkedRound vista weights N)=
      checkedRounds vista weights N := by
  rw [←List.range_eq_range']
  rfl
theorem checkedRounds_iff (vista : Executable.Vista) (weights : Array Nat) (N : Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) :
    checkedRounds vista weights N=true ↔
      ∀ r : Fin (vista.node vista.bottom).level,
        (∀ u : LevelIndex vista r.val,childCount vista weights r.val u.val.val ≤ weight weights u.val.val) ∧
        (hidden N vista weights r.val=0 → ∀ u : LevelIndex vista r.val,
          supply vista weights r.val u.val.val=demand vista weights r.val u.val.val) ∧
        (0<hidden N vista weights r.val → ∀ u : LevelIndex vista r.val,leaving vista weights r.val u.val.val=0 →
          demand vista weights r.val u.val.val ≤ supply vista weights r.val u.val.val) ∧
        (1<N → connectedCheck (roundArc N vista weights r.val)=true) := by
  simp only [checkedRounds,List.all_eq_true,List.mem_range,checkedRound_iff vista weights N _ valid length]
  constructor
  · intro checked r
    exact checked r.val r.isLt
  · intro checked r inside
    exact checked ⟨r,inside⟩
def checkedVerifier (vista : Executable.Vista) (weights : Array Nat) (ell N : Nat) : Bool :=
  vista.valid && countsShapeCheck weights vista.nodes.size &&
    decide (weight weights vista.bottom=1) &&
    initialScanCheck vista.nodes.toList weights.toList ell N && checkedRounds vista weights N
theorem checkedVerifier_eq (vista : Executable.Vista) (weights : Array Nat) (ell N : Nat) :
    checkedVerifier vista weights ell N=verify vista weights ell N := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff_checks]
  constructor
  · intro accepted
    simp only [checkedVerifier,Bool.and_eq_true,decide_eq_true_eq] at accepted
    rcases accepted with ⟨⟨⟨⟨valid,shape⟩,bottom⟩,initial⟩,rounds⟩
    obtain ⟨length,positive⟩ := (countsShapeCheck_iff weights vista.nodes.size).mp shape
    rw [initialScanCheck_verifier_component vista weights ell N length,decide_eq_true_eq] at initial
    obtain ⟨leaders,order,initialLeaders,initialNonleaders⟩ := initial
    have checked := (checkedRounds_iff vista weights N valid length).mp rounds
    refine ⟨valid,length,leaders,order,positive,bottom,initialLeaders,initialNonleaders,?_,?_,?_,?_⟩
    · intro r inside
      exact (checked ⟨r,inside⟩).1
    · intro r inside
      exact (checked ⟨r,inside⟩).2.1
    · intro r inside
      exact (checked ⟨r,inside⟩).2.2.1
    · intro r inside nontrivial
      exact (connectedCheck_iff _).mp ((checked ⟨r,inside⟩).2.2.2 nontrivial)
  · intro checked
    have shape := (countsShapeCheck_iff weights vista.nodes.size).mpr ⟨checked.length,checked.positive⟩
    have initial : initialScanCheck vista.nodes.toList weights.toList ell N=true := by
      rw [initialScanCheck_verifier_component vista weights ell N checked.length,decide_eq_true_eq]
      exact ⟨checked.leaders_positive,checked.order_ge_leaders,checked.initial_leaders,checked.initial_nonleaders⟩
    have rounds : checkedRounds vista weights N=true := by
      apply (checkedRounds_iff vista weights N checked.valid checked.length).mpr
      intro r
      exact ⟨checked.refinement r.val r.isLt,checked.balance_full r.val r.isLt,
        checked.balance_no_leaving r.val r.isLt,
        fun nontrivial=>(connectedCheck_iff _).mpr (checked.connected r.val r.isLt nontrivial)⟩
    simp only [checkedVerifier,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨checked.valid,shape⟩,checked.bottom_one⟩,initial⟩,rounds⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine RealizabilityVerifier RealizabilityVerifier.CompactGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem roundComputedTables_actual (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) (N r : Nat) :
    roundComputedTables vista.nodes.toList weights.toList N r=
      graphTablesOfFields (actualFields N vista weights r) := by
  have visible : roundVisibleValue vista.nodes.toList weights.toList r=
      ((Executable.levelNodes vista (r+1)).map (weight weights)).sum :=
    levelRangeSum_vista vista weights (r+1) length
  funext i
  fin_cases i
  · exact maskSlots_new_values N vista weights r
  · exact maskSlots_old_values N vista weights r
  · change List.replicate vista.nodes.toList.length false++
      [decide (0<N-roundVisibleValue vista.nodes.toList weights.toList r)]=_
    rw [Array.length_toList,visible]
    exact maskSlots_outside_values N vista weights r
  · exact maskSlots_degree_values N vista weights r
  · change leavingRangeValues vista.nodes.toList weights.toList (r+1) 0 (vista.nodes.toList.length+1)=
      vectorBits (actualFields N vista weights r).leavingPositive
    simpa only [Array.length_toList] using
      leavingRangeValues_actual N vista weights length r
  · change deficitRangeValues vista.nodes.toList weights.toList (r+1) 0 (vista.nodes.toList.length+1)=
      vectorBits (actualFields N vista weights r).deficitPositive
    simpa only [Array.length_toList] using
      deficitRangeValues_actual N vista weights valid length r
  · exact parentMatrixValues_actual N vista weights r
  · exact incomingMatrixValues_actual N vista weights r
theorem roundComputedCheck_actual (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size) (N r : Nat) :
    roundComputedCheck vista.nodes.toList weights.toList N r=checkedRound vista weights N r := by
  unfold roundComputedCheck roundNumericValue checkedRound
  rw [roundComputedTables_actual vista weights valid length,Array.length_toList,graphFieldsAnswer_actual,
    maskSlots_old_values N vista weights r]
  dsimp only [roundVisibleValue]
  rw [levelRangeSum_vista vista weights (r+1) length]
theorem roundCheck_actual (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (N r : Nat) (accepted : Bool) (tail : List Bool) (extra : Fin 3→List Bool) :
    ∃ time ≤ 1000000000000000000000000*(roundSize vista.nodes.toList weights.toList N r)^24,
      Executes roundCheck
        (roundFile (roundInputData vista.nodes.toList weights.toList N r (accepted::tail) extra)) time
        (roundFile (roundInputData vista.nodes.toList weights.toList N r
          ((accepted && checkedRound vista weights N r)::tail) extra)) := by
  have sorted (node : Executable.Node) (member : node∈vista.nodes.toList) :
      Executable.countsSorted node.incoming=true := by
    obtain ⟨index,inside,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
    simpa [Executable.Vista.node,inside] using mass_sorted_of_valid vista valid index inside
  simpa only [roundComputedCheck_actual vista weights valid length N r] using
    roundCheck_executes vista.nodes.toList weights.toList
      (by simpa only [Array.length_toList] using length) sorted N r accepted tail extra
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine RealizabilityVerifier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
def roundItem : Routine 98 := sequence roundCheck (DagValidation.incrementRoutine 97 0 83 2)
theorem roundItem_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (N r : Nat) (accepted : Bool) (tail : List Bool) (extra : Fin 3→List Bool) :
    ∃ time ≤ 2000000000000000000000000*(roundSize vista.nodes.toList weights.toList N r)^24,
      Executes roundItem
        (roundFile (roundInputData vista.nodes.toList weights.toList N r (accepted::tail) extra)) time
        (roundFile (roundInputData vista.nodes.toList weights.toList N (r+1)
          ((accepted && checkedRound vista weights N r)::tail) extra)) := by
  obtain ⟨checkTime,checkBound,checkRun⟩ := roundCheck_actual vista weights valid length N r accepted tail extra
  let result := (accepted && checkedRound vista weights N r)::tail
  let ready := roundFile (roundInputData vista.nodes.toList weights.toList N r result extra)
  obtain ⟨incrementTime,incrementBound,incrementing⟩ := DagValidation.increment_natural 97 0 83 2
    (by decide) (by decide) (by decide) ready (by simp [ready,roundFile]) (by simp [ready,roundFile])
    r (by simp [ready,roundFile,roundInputData])
  have final : Function.update ready 83 (r+1).bits=
      roundFile (roundInputData vista.nodes.toList weights.toList N (r+1) result extra) := by
    change Function.update (roundFile _) (roundContext 3) (r+1).bits=_
    rw [roundFile_update]
    congr 1
    funext i
    fin_cases i <;> simp [roundInputData]
  rw [final] at incrementing
  let S := roundSize vista.nodes.toList weights.toList N r
  change checkTime ≤ 1000000000000000000000000*S^24 at checkBound
  have linear : S ≤ S^24 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^24 := Nat.one_le_pow _ _ (roundSize_positive _ _ _ _)
  have rSmall : r.size ≤ S := by dsimp only [S,roundSize];omega
  have execution := checkRun.sequence incrementing
  exact ⟨_,by change _ ≤ 2000000000000000000000000*S^24;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end


