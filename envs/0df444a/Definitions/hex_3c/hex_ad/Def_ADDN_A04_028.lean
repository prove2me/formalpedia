-- Prove2me | Definitions.hex_3c.hex_ad.Def_ADDN_A04_028
-- name    : ADDN_A04_028
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:11:53.371799+00:00
-- url     : https://prove2.me/theorems/3cadf012-8868-5386-9190-80235a0b6a3d
-- title:
--   ADDN library part A04_028
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditDescendantPreserving`, `Counting.StackAuditDescendantOuterLevel`, `Counting.StackAuditDescendantOuterCheck`, `Counting.StackAuditDescendantOuterSelection`, `Counting.StackAuditDescendantOuterItem`, `Counting.StackAuditDescendantCompleteLoop`, `Counting.StackAuditDescendantCompleteSetup`, `Counting.StackAuditDescendantComplete`, `Counting.StackDagAddCountHeader` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A03_022`, `Definitions.Def_ADDN_A02_029`, `Definitions.Def_ADDN_A03_033`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_26.hex_8b.Def_ADDN_A03_022
import Definitions.hex_d2.hex_27.Def_ADDN_A02_029
import Definitions.hex_22.hex_bd.Def_ADDN_A03_033

section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def checkRoles : Fin 40 ↪ Fin 48 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b same;exact Fin.ext (congrArg (fun r:Fin 48=>r.val) same)⟩
def preservingCheck : Routine 46 := sequence (ofProgram (ListPrograms.copyProgram 45 46 17 0))
  (sequence (relocate checkAncestor checkRoles) (clear 17))
theorem preservingCheck_executes (store : Store 46) (vista : Executable.Vista)
    (weights : Array Nat) (last ancestor : Nat) (steps : List Bool)
    (source : store 46=(Encoding.array Encoding.node).encode vista.nodes)
    (weightsAt : store 32=(Encoding.array Encoding.natural).encode weights)
    (query : store 33=Encoding.natural.encode ancestor)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (stepBudget : store 38=steps)
    (empty : ∀ r : Fin 48,r.val<40 → r≠29 → r≠32 → r≠33 → r≠34 → r≠38 → store r=[]) :
    ∃ time ≤ 19000000000*((store 46).length+(store 32).length+(store 33).length+
        steps.length+(ancestor+1).size+last.size+1)^6,
      Executes preservingCheck store time
        (Function.update store 35 [decide (Executable.descendantCountRange vista steps.length last ancestor
          0 vista.nodes.size ≤ weights[ancestor]?.getD 0)]) := by
  have a:=copy_executes 45 (46:Fin 48) 17 0 (by decide) (by decide) (by decide) store
    (empty 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [empty 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),List.append_nil] at a
  let copied:=Function.update store 17 (store 46)
  let localStore : Store 38:=copied ∘ checkRoles
  obtain ⟨time,bound,b⟩:=checkAncestor_executes localStore vista weights last ancestor steps
    (by simp [localStore,copied,checkRoles,source])
    (by simp [localStore,copied,checkRoles,weightsAt])
    (by simp [localStore,copied,checkRoles,query])
    (by simp [localStore,copied,checkRoles,lastAt])
    (by simp [localStore,copied,checkRoles,target])
    (by simp [localStore,copied,checkRoles,stepBudget])
    (by simp [localStore,copied,checkRoles,empty])
    (by simp [localStore,copied,checkRoles,empty])
    (by simp [localStore,copied,checkRoles,empty])
    (by simp [localStore,copied,checkRoles,empty])
    (by simp [localStore,copied,checkRoles,empty])
    (by simp [localStore,copied,checkRoles,empty]) (by
      intro r small different
      fin_cases r <;> simp_all [localStore,copied,checkRoles])
  let answer:=decide (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size ≤
    weights[ancestor]?.getD 0)
  let checked:=Function.update (Function.update copied 17 (Encoding.sequence Encoding.node vista.nodes.toList))
    35 [answer]
  have checking : Executes (relocate checkAncestor checkRoles) copied time checked := by
    apply relocate_executes_frame _ checkRoles copied checked localStore _ time rfl _ _ b
    · intro r;fin_cases r <;> simp [checked,localStore,checkRoles,answer]
    · intro r outside
      have n17 : r≠17 := by intro same;subst r;exact outside 17 rfl
      have n35 : r≠35 := by intro same;subst r;exact outside 35 rfl
      simp [checked,n17,n35]
  have c:=clear_executes (17:Fin 48) checked
  have table : checked 17=Encoding.sequence Encoding.node vista.nodes.toList := by simp [checked]
  rw [table] at c
  have final : Function.update checked 17 []=Function.update store 35 [answer] := by
    funext r
    by_cases r17:r=17 <;> by_cases r35:r=35 <;>
      simp [checked,copied,r17,r35,empty]
  rw [final] at c
  have bareBound : (Encoding.sequence Encoding.node vista.nodes.toList).length ≤ (store 46).length := by
    rw [source]
    change (Encoding.sequence Encoding.node vista.nodes.toList).length ≤
      (Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList).length
    simp only [List.length_append];omega
  have tableAt : (localStore 17).length=(store 46).length := by simp [localStore,copied,checkRoles]
  have weightsSame : (localStore 32).length=(store 32).length := by simp [localStore,copied,checkRoles]
  have querySame : (localStore 33).length=(store 33).length := by simp [localStore,copied,checkRoles]
  rw [tableAt,weightsSame,querySame] at bound
  let K:=(store 46).length+(store 32).length+(store 33).length+
    steps.length+(ancestor+1).size+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have linear : K ≤ K^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ positive
  have tableBound : (store 46).length ≤ K := by dsimp only [K];omega
  refine ⟨_,?_,a.sequence (checking.sequence c)⟩
  change 5*(store 46).length+2+1+(time+1+
    ((Encoding.sequence Encoding.node vista.nodes.toList).length+1)) ≤ 19000000000*K^6
  change time ≤ 18000000000*K^6 at bound
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def outerLevelRoles : Fin 40 ↪ Fin 48 :=
  ⟨fun r=>if r=34 then 40 else ⟨r.val,by omega⟩,by decide⟩
def outerLevel : Routine 46 := sequence (ofProgram (ListPrograms.copyProgram 45 46 17 0))
  (sequence (relocate readTable checkRoles)
    (sequence (ofProgram (ListPrograms.copyProgram 45 43 18 0))
      (sequence (relocate levelTest outerLevelRoles) (sequence (clear 17) (clear 30)))))
theorem outerLevel_executes (store : Store 46) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (anchor : Nat)
    (source : store 46=(Encoding.array Encoding.node).encode vista.nodes)
    (indexAt : (store 43).length=index.val) (anchorAt : store 40=anchor.bits)
    (empty : ∀ r : Fin 48,r.val<29 ∨ r=30 ∨ r=35 → store r=[]) :
    ∃ time ≤ 12000*((store 46).length+anchor.size+1)^4,
      Executes outerLevel store time
        (Function.update store 35 [decide ((vista.node index.val).level=anchor)]) := by
  have a:=copy_executes 45 (46:Fin 48) 17 0 (by decide) (by decide) (by decide) store
    (empty 0 (by decide))
  rw [empty 17 (by decide),List.append_nil] at a
  let copied:=Function.update store 17 (store 46)
  let headerStore : Store 38:=copied ∘ checkRoles
  obtain ⟨headerTime,headerBound,b⟩:=readTable_executes headerStore vista.nodes
    (by simp [headerStore,copied,checkRoles,source])
    (by simp [headerStore,copied,checkRoles,empty]) (by
      intro r small different;fin_cases r <;> simp_all [headerStore,copied,checkRoles])
  let ready:=Function.update (Function.update copied 17 (Encoding.sequence Encoding.node vista.nodes.toList))
    30 (List.replicate vista.nodes.size true)
  have header : Executes (relocate readTable checkRoles) copied headerTime ready := by
    apply relocate_executes_frame _ checkRoles copied ready headerStore _ headerTime rfl _ _ b
    · intro r;fin_cases r <;> simp [ready,headerStore,checkRoles,tableReady]
    · intro r outside
      have n17:r≠17 := by intro same;subst r;exact outside 17 rfl
      have n30:r≠30 := by intro same;subst r;exact outside 30 rfl
      simp [ready,n17,n30]
  have c:=copy_executes 45 (43:Fin 48) 18 0 (by decide) (by decide) (by decide) ready
    (by simp [ready,copied,empty])
  have indexStill : ready 43=store 43 := by simp [ready,copied]
  have vacant : ready 18=[] := by simp [ready,copied,empty]
  rw [indexStill,vacant,List.append_nil,indexAt] at c
  let indexed:=Function.update ready 18 (store 43)
  let levelStore : Store 38:=indexed ∘ outerLevelRoles
  obtain ⟨levelTime,levelBound,d⟩:=levelTest_executes levelStore vista index anchor
    (by simp [levelStore,indexed,outerLevelRoles,ready])
    (by simpa [levelStore,indexed,outerLevelRoles] using indexAt)
    (by simp [levelStore,indexed,outerLevelRoles,ready,copied,anchorAt]) (by
      intro r small n17 n18 n24 n25
      fin_cases r <;> simp_all [levelStore,indexed,outerLevelRoles,ready,copied])
  have priorFlag : levelStore 35=[] := by simp [levelStore,indexed,outerLevelRoles,ready,copied,empty]
  rw [priorFlag] at d
  let checked:=Function.update ready 35 [decide ((vista.node index.val).level=anchor)]
  have checking : Executes (relocate levelTest outerLevelRoles) indexed levelTime checked := by
    apply relocate_executes_frame _ outerLevelRoles indexed checked levelStore _ levelTime rfl _ _ d
    · intro r;fin_cases r <;> simp [checked,levelStore,indexed,outerLevelRoles,ready,copied,empty]
    · intro r outside
      have n18:r≠18 := by intro same;subst r;exact outside 18 rfl
      have n35:r≠35 := by intro same;subst r;exact outside 35 rfl
      simp [checked,indexed,n18,n35]
  have e:=clear_executes (17:Fin 48) checked
  have table : checked 17=Encoding.sequence Encoding.node vista.nodes.toList := by simp [checked,ready]
  rw [table] at e
  let erased:=Function.update checked 17 []
  have f:=clear_executes (30:Fin 48) erased
  have count : erased 30=List.replicate vista.nodes.size true := by simp [erased,checked,ready]
  rw [count,List.length_replicate] at f
  have final : Function.update erased 30 []=
      Function.update store 35 [decide ((vista.node index.val).level=anchor)] := by
    funext r
    by_cases r17:r=17 <;> by_cases r30:r=30 <;> by_cases r35:r=35 <;>
      simp [erased,checked,ready,copied,r17,r30,r35,empty]
  rw [final] at f
  have bareBound : (Encoding.sequence Encoding.node vista.nodes.toList).length ≤ (store 46).length := by
    rw [source]
    change (Encoding.sequence Encoding.node vista.nodes.toList).length ≤
      (Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList).length
    simp only [List.length_append];omega
  have nodeCount:=DagValidation.node_sequence_count_le vista.nodes.toList
  rw [Array.length_toList] at nodeCount
  have tableAt : (headerStore 17).length=(store 46).length := by simp [headerStore,copied,checkRoles]
  have bareAt : (levelStore 17).length=(Encoding.sequence Encoding.node vista.nodes.toList).length := by
    simp [levelStore,indexed,outerLevelRoles,ready]
  rw [tableAt] at headerBound
  rw [bareAt] at levelBound
  let K:=(store 46).length+anchor.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have headerLimit : headerTime ≤ 2000*K^4 := headerBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [K];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have levelLimit : levelTime ≤ 9000*K^4 := levelBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [K];omega) 4))
  have linear : K ≤ K^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^4:=Nat.one_le_pow _ _ positive
  have tableBound : (store 46).length ≤ K := by dsimp only [K];omega
  have inside:=index.isLt
  refine ⟨_,?_,a.sequence (header.sequence (c.sequence (checking.sequence (e.sequence f))))⟩
  change 5*(store 46).length+2+1+(headerTime+1+(5*index.val+2+1+
    (levelTime+1+((Encoding.sequence Encoding.node vista.nodes.toList).length+1+1+(vista.nodes.size+1))))) ≤ 12000*K^4
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def outerCheck : Routine 46 := sequence prepareQuery (sequence preservingCheck (clear 33))
theorem outerCheck_executes (store : Store 46) (vista : Executable.Vista)
    (weights : Array Nat) (last : Nat) (index : Fin vista.nodes.size) (steps : List Bool)
    (source : store 46=(Encoding.array Encoding.node).encode vista.nodes)
    (weightsAt : store 32=(Encoding.array Encoding.natural).encode weights)
    (indexAt : (store 43).length=index.val)
    (lastAt : store 34=last.bits) (target : store 29=(index.val+1).bits)
    (stepBudget : store 38=steps)
    (empty : ∀ r : Fin 48,r.val<40 → r≠29 → r≠32 → r≠34 → r≠38 → store r=[]) :
    ∃ time ≤ 80000000000000*((store 46).length+(store 32).length+steps.length+last.size+1)^6,
      Executes outerCheck store time
        (Function.update store 35 [decide (Executable.descendantCountRange vista steps.length last index.val
          0 vista.nodes.size ≤ weights[index.val]?.getD 0)]) := by
  obtain ⟨queryTime,queryBound,a⟩:=prepareQuery_executes store
    (empty 0 (by decide) (by decide) (by decide) (by decide) (by decide))
    (empty 18 (by decide) (by decide) (by decide) (by decide) (by decide))
    (empty 31 (by decide) (by decide) (by decide) (by decide) (by decide))
    (empty 33 (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [indexAt] at a queryBound
  let queried:=Function.update store 33 (Encoding.natural.encode index.val)
  obtain ⟨checkTime,checkBound,b⟩:=preservingCheck_executes queried vista weights last index.val steps
    (by simp [queried,source]) (by simp [queried,weightsAt]) (by simp [queried])
    (by simp [queried,lastAt]) (by simp [queried,target]) (by simp [queried,stepBudget]) (by
      intro r small n29 n32 n33 n34 n38
      simp [queried,n33,empty r small n29 n32 n34 n38])
  let answer:=decide (Executable.descendantCountRange vista steps.length last index.val 0 vista.nodes.size ≤
    weights[index.val]?.getD 0)
  let checked:=Function.update queried 35 [answer]
  have c:=clear_executes (33:Fin 48) checked
  have queryAt : checked 33=Encoding.natural.encode index.val := by simp [checked,queried]
  rw [queryAt,Encoding.natural_length] at c
  have final : Function.update checked 33 []=Function.update store 35 [answer] := by
    funext r
    by_cases r33:r=33 <;> by_cases r35:r=35 <;> simp [checked,queried,r33,r35,empty]
  rw [final] at c
  have tableAt : (queried 46).length=(store 46).length := by simp [queried]
  have weightsSame : (queried 32).length=(store 32).length := by simp [queried]
  have querySize : (queried 33).length=2*index.val.size+1 := by simp [queried,Encoding.natural_length]
  rw [tableAt,weightsSame,querySize] at checkBound
  have nodes : vista.nodes.size ≤ (store 46).length := by
    rw [source]
    exact Encoding.array_size_le_length _ _ (by intro node _;exact Encoding.node_positive_length node)
  have indexBound:=index.isLt
  have width : index.val.size ≤ index.val:=Nat.size_le.mpr Nat.lt_two_pow_self
  have codeWidth : (index.val+1).size ≤ index.val+1:=Nat.size_le.mpr Nat.lt_two_pow_self
  let K:=(store 46).length+(store 32).length+steps.length+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have factor : (store 46).length+(store 32).length+(2*index.val.size+1)+steps.length+
      (index.val+1).size+last.size+1 ≤ 4*K := by dsimp only [K];omega
  have scaled:=checkBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor 6))
  have checkLimit : checkTime ≤ 77824000000000*K^6 := by nlinarith only [scaled]
  have small : index.val+1 ≤ K := by dsimp only [K];omega
  have queryLimit : queryTime ≤ 20*K^2 := queryBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2))
  have square : K^2 ≤ K^6:=Nat.pow_le_pow_right positive (by decide)
  have linear : K ≤ K^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ positive
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change queryTime+1+(checkTime+1+(2*index.val.size+1+1)) ≤ 80000000000000*K^6
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def checkSelected : Routine 46 := sequence outerLevel
  (branchRoutine 35 outerCheck (pushBit 35 true))
theorem checkSelected_executes (store : Store 46) (vista : Executable.Vista)
    (weights : Array Nat) (anchor last : Nat) (index : Fin vista.nodes.size) (steps : List Bool)
    (stepCount : steps.length=last-anchor)
    (source : store 46=(Encoding.array Encoding.node).encode vista.nodes)
    (weightsAt : store 32=(Encoding.array Encoding.natural).encode weights)
    (indexAt : (store 43).length=index.val)
    (anchorAt : store 40=anchor.bits) (lastAt : store 34=last.bits)
    (target : store 29=(index.val+1).bits) (stepBudget : store 38=steps)
    (empty : ∀ r : Fin 48,r.val<40 → r≠29 → r≠32 → r≠34 → r≠38 → store r=[]) :
    ∃ time ≤ 81000000000000*((store 46).length+(store 32).length+steps.length+anchor.size+last.size+1)^6,
      Executes checkSelected store time
        (Function.update store 35 [Executable.auditAncestor vista weights anchor last index.val]) := by
  obtain ⟨levelTime,levelBound,a⟩:=outerLevel_executes store vista index anchor source indexAt anchorAt (by
    intro r small
    apply empty r
    all_goals rcases small with small|rfl|rfl <;> simp_all
    all_goals omega)
  let selected:=decide ((vista.node index.val).level=anchor)
  let marked:=Function.update store 35 [selected]
  have restored : Function.update marked 35 []=store := by
    simp only [marked,Function.update_idem]
    rw [←empty 35 (by decide) (by decide) (by decide) (by decide) (by decide),Function.update_eq_self]
  let K:=(store 46).length+(store 32).length+steps.length+anchor.size+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have levelLimit : levelTime ≤ 12000*K^6 := levelBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [K];omega) 4).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ positive
  by_cases matchLevel : (vista.node index.val).level=anchor
  · obtain ⟨checkTime,checkBound,b⟩:=outerCheck_executes store vista weights last index steps source weightsAt
      indexAt lastAt target stepBudget empty
    have same : Executable.auditAncestor vista weights anchor last index.val=
        decide (Executable.descendantCountRange vista steps.length last index.val 0 vista.nodes.size ≤
          weights[index.val]?.getD 0) := by
      simp only [Executable.auditAncestor,if_pos matchLevel,Executable.auditDescendantAt,stepCount]
    rw [←same] at b
    have branch:=branch_executes_true (35:Fin 48) outerCheck (pushBit 35 true) marked _ [] checkTime
      (by simp [marked,selected,matchLevel]) (by rw [restored];exact b)
    have checkLimit : checkTime ≤ 80000000000000*K^6 := checkBound.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [K];omega) 6))
    refine ⟨_,?_,a.sequence branch⟩
    change levelTime+1+(1+checkTime) ≤ 81000000000000*K^6
    omega
  · have same : Executable.auditAncestor vista weights anchor last index.val=true := by
      simp [Executable.auditAncestor,matchLevel]
    rw [same]
    have b:=pushBit_executes (35:Fin 48) true store
    rw [empty 35 (by decide) (by decide) (by decide) (by decide) (by decide)] at b
    have branch:=branch_executes_false (35:Fin 48) outerCheck (pushBit 35 true) marked _ [] 1
      (by simp [marked,selected,matchLevel]) (by rw [restored];exact b)
    refine ⟨_,?_,a.sequence branch⟩
    change levelTime+1+(1+1) ≤ 81000000000000*K^6
    omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def accumulateAdvance : Routine 46 := sequence (move 45 35 45 0)
  (sequence (ofProgram (combineFlagsProgram 46 45))
    (sequence (DagValidation.incrementRoutine 45 0 29 1) (pushBit 43 true)))
theorem accumulateAdvance_executes (store : Store 46) (index : Nat) (accepted hit : Bool)
    (tail : List Bool) (flag : store 35=[hit]) (accumulator : store 45=accepted::tail)
    (current : store 29=(index+1).bits) (e0 : store 0=[]) (e1 : store 1=[]) :
    ∃ time ≤ 4*(index+1).size+25,
      Executes accumulateAdvance store time
        (Function.update (Function.update (Function.update (Function.update store 35 [])
          45 ((accepted && hit)::tail)) 29 (index+1+1).bits) 43 (true::store 43)) := by
  have a:=move_executes 45 (35:Fin 48) 45 0 (by decide) (by decide) (by decide) store e0
  rw [flag,accumulator] at a
  let moved:=Function.update (Function.update store 35 []) 45 (hit::accepted::tail)
  have movedEq : Function.update (Function.update store 45 ([hit] ++ accepted::tail)) 35 []=moved := by
    funext r
    by_cases r35 : r=35 <;> by_cases r45 : r=45 <;> simp [moved,r35,r45]
  rw [movedEq] at a
  have b:=combineFlags_executes 46 (45:Fin 48) moved accepted hit tail (by simp [moved])
  let combined:=Function.update (Function.update store 35 []) 45 ((accepted && hit)::tail)
  have same : Function.update moved 45 ((accepted && hit)::tail)=combined := by simp [moved,combined]
  rw [same] at b
  obtain ⟨time,bound,c⟩:=DagValidation.increment_natural 45 (0:Fin 48) 29 1
    (by decide) (by decide) (by decide) combined
    (by simp [combined,e0]) (by simp [combined,e1]) (index+1) (by simp [combined,current])
  let advanced:=Function.update combined 29 (index+1+1).bits
  have d:=pushBit_executes (43:Fin 48) true advanced
  have indexAt : advanced 43=store 43 := by simp [advanced,combined]
  rw [indexAt] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  simp only [List.length_cons,List.length_nil]
  omega
def outerItem : Routine 46 := sequence checkSelected accumulateAdvance
def outerItemResult (store : Store 46) (index : Nat) (accepted hit : Bool) (tail : List Bool) : Store 46 :=
  Function.update (Function.update (Function.update store 45 ((accepted && hit)::tail))
    29 (index+1+1).bits) 43 (true::store 43)
theorem outerItem_executes (store : Store 46) (vista : Executable.Vista)
    (weights : Array Nat) (anchor last : Nat) (index : Fin vista.nodes.size) (steps : List Bool)
    (stepCount : steps.length=last-anchor) (accepted : Bool) (tail : List Bool)
    (source : store 46=(Encoding.array Encoding.node).encode vista.nodes)
    (weightsAt : store 32=(Encoding.array Encoding.natural).encode weights)
    (indexAt : (store 43).length=index.val) (anchorAt : store 40=anchor.bits)
    (lastAt : store 34=last.bits) (target : store 29=(index.val+1).bits)
    (stepBudget : store 38=steps) (accumulator : store 45=accepted::tail)
    (empty : ∀ r : Fin 48,r.val<40 → r≠29 → r≠32 → r≠34 → r≠38 → store r=[]) :
    ∃ time ≤ 82000000000000*((store 46).length+(store 32).length+steps.length+anchor.size+last.size+1)^6,
      Executes outerItem store time
        (outerItemResult store index.val accepted
          (Executable.auditAncestor vista weights anchor last index.val) tail) := by
  obtain ⟨checkTime,checkBound,a⟩:=checkSelected_executes store vista weights anchor last index steps stepCount
    source weightsAt indexAt anchorAt lastAt target stepBudget empty
  let hit:=Executable.auditAncestor vista weights anchor last index.val
  let checked:=Function.update store 35 [hit]
  obtain ⟨advanceTime,advanceBound,b⟩:=accumulateAdvance_executes checked index.val accepted hit tail
    (by simp [checked]) (by simp [checked,accumulator]) (by simp [checked,target])
    (by simp [checked,empty]) (by simp [checked,empty])
  have restored : Function.update checked 35 []=store := by
    simp only [checked,Function.update_idem]
    rw [←empty 35 (by decide) (by decide) (by decide) (by decide) (by decide),Function.update_eq_self]
  rw [restored] at b
  have unchanged : checked 43=store 43 := by simp [checked]
  rw [unchanged] at b
  have nodes : vista.nodes.size ≤ (store 46).length := by
    rw [source]
    exact Encoding.array_size_le_length _ _ (by intro node _;exact Encoding.node_positive_length node)
  have codeWidth : (index.val+1).size ≤ index.val+1:=Nat.size_le.mpr Nat.lt_two_pow_self
  have inside:=index.isLt
  let K:=(store 46).length+(store 32).length+steps.length+anchor.size+last.size+1
  have width : (index.val+1).size ≤ K := by dsimp only [K];omega
  have linear : K ≤ K^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ (by dsimp only [K];omega)
  change checkTime ≤ 81000000000000*K^6 at checkBound
  refine ⟨_,?_,a.sequence b⟩
  change checkTime+1+advanceTime ≤ 82000000000000*K^6
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
def completeFile (vista : Executable.Vista) (weights : Array Nat) (anchor last start count : Nat)
    (accepted : Bool) : Store 46 := fun r=>
  if r=29 then (start+1).bits else if r=32 then (Encoding.array Encoding.natural).encode weights
  else if r=34 then last.bits else if r=38 then List.replicate (last-anchor) true
  else if r=40 then anchor.bits else if r=43 then List.replicate start true
  else if r=44 then List.replicate count true else if r=45 then [accepted]
  else if r=46 then (Encoding.array Encoding.node).encode vista.nodes else []
abbrev completeLoop : Routine 46 := forEach 44 outerItem
theorem completeLoop_executes (vista : Executable.Vista) (weights : Array Nat)
    (anchor last start count : Nat) (inside : start+count≤ vista.nodes.size) (accepted : Bool) :
    ∃ time ≤ count*(82000000000000*
        (((Encoding.array Encoding.node).encode vista.nodes).length+
          ((Encoding.array Encoding.natural).encode weights).length+(last-anchor)+anchor.size+last.size+1)^6+2)+1,
      Executes completeLoop (completeFile vista weights anchor last start count accepted) time
        (completeFile vista weights anchor last (start+count) 0
          (accepted && Executable.auditDescendantRange vista weights anchor last start count)) := by
  induction count generalizing start accepted with
  | zero=>
    let store:=completeFile vista weights anchor last start 0 accepted
    have empty : store 44=[] := by simp [store,completeFile]
    obtain ⟨run,halt⟩:=repeat_empty (44:Fin 48) outerItem store empty
    refine ⟨1,by simp,⟨1,store⟩,run,halt,?_⟩
    simp [store]
  | succ count ih=>
    let store:=completeFile vista weights anchor last start (count+1) accepted
    let popped:=completeFile vista weights anchor last start count accepted
    have consumed : Function.update store 44 (List.replicate count true)=popped := by
      funext r
      fin_cases r <;> simp [store,popped,completeFile]
    let index : Fin vista.nodes.size:=⟨start,by omega⟩
    have work (r:Fin 48) (small:r.val<40) (n29:r≠29) (n32:r≠32) (n34:r≠34) (n38:r≠38) : popped r=[] := by
      have n40:r≠40:=by intro eq;subst r;norm_num at small
      have n43:r≠43:=by intro eq;subst r;norm_num at small
      have n44:r≠44:=by intro eq;subst r;norm_num at small
      have n45:r≠45:=by intro eq;subst r;norm_num at small
      have n46:r≠46:=by intro eq;subst r;norm_num at small
      simp [popped,completeFile,n29,n32,n34,n38,n40,n43,n44,n45,n46]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=outerItem_executes popped vista weights
      anchor last index (List.replicate (last-anchor) true) (by simp) accepted []
      (by simp [popped,completeFile]) (by simp [popped,completeFile])
      (by simp [popped,completeFile,index]) (by simp [popped,completeFile])
      (by simp [popped,completeFile]) (by simp [popped,completeFile,index])
      (by simp [popped,completeFile]) (by simp [popped,completeFile]) work
    let hit:=Executable.auditAncestor vista weights anchor last start
    have middle : outerItemResult popped start accepted hit []=
        completeFile vista weights anchor last (start+1) count (accepted && hit) := by
      funext r
      fin_cases r <;> simp [outerItemResult,popped,completeFile,List.replicate_succ]
    change bodyFinish.store=outerItemResult popped start accepted hit [] at bodyStore
    rw [middle] at bodyStore
    have first:=repeat_iteration (44:Fin 48) outerItem store true (List.replicate count true)
      (by simp [store,completeFile,List.replicate_succ]) bodyTime bodyFinish
      (by rw [consumed];exact bodyRun) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih (start+1) (by omega) (accepted && hit)
    have final : completeFile vista weights anchor last (start+1+count) 0
        ((accepted && hit) && Executable.auditDescendantRange vista weights anchor last (start+1) count)=
        completeFile vista weights anchor last (start+(count+1)) 0
          (accepted && Executable.auditDescendantRange vista weights anchor last start (count+1)) := by
      simp only [Executable.auditDescendantRange_succ,Bool.and_assoc,hit,
        Nat.add_left_comm,Nat.add_comm]
    have table : popped 46=(Encoding.array Encoding.node).encode vista.nodes := by simp [popped,completeFile]
    have values : popped 32=(Encoding.array Encoding.natural).encode weights := by simp [popped,completeFile]
    rw [table,values,List.length_replicate] at bodyBound
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · rw [Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,first,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
abbrev startComplete : Routine 46 := sequence prepareRounds
  (sequence (pushBit 29 true) (pushBit 45 true))
theorem startComplete_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat)
    (fits : last≤ vista.nodes.size) :
    ∃ time ≤ 2200*(vista.nodes.size+last.size+anchor.size+1)^3,
      Executes startComplete (completeHeaderFile vista weights anchor last) time
        (completeFile vista weights anchor last 0 vista.nodes.size true) := by
  let initial:=completeHeaderFile vista weights anchor last
  obtain ⟨roundTime,roundBound,a⟩:=prepareRounds_exact initial last anchor vista.nodes.size fits
    (by simp [initial,completeHeaderFile,completeNodesFile,completeInputFile])
    (by simp [initial,completeHeaderFile,completeNodesFile,completeInputFile])
    (by simp [initial,completeHeaderFile]) (by
      intro r member
      fin_cases r <;> simp_all [initial,completeHeaderFile,completeNodesFile,completeInputFile,roundWorkspace])
  let ready:=Function.update initial 38 (List.replicate (last-anchor) true)
  have b:=pushBit_executes (29:Fin 48) true ready
  have e29 : ready 29=[] := by simp [ready,initial,completeHeaderFile,completeNodesFile,completeInputFile]
  rw [e29] at b
  let indexed:=Function.update ready 29 [true]
  have c:=pushBit_executes (45:Fin 48) true indexed
  have e45 : indexed 45=[] := by simp [indexed,ready,initial,completeHeaderFile,completeNodesFile,completeInputFile]
  rw [e45] at c
  have final : Function.update indexed 45 [true]=completeFile vista weights anchor last 0 vista.nodes.size true := by
    funext r
    fin_cases r <;> simp [indexed,ready,initial,completeHeaderFile,completeNodesFile,completeInputFile,completeFile,Nat.bits]
  rw [final] at c
  have one : 1≤(vista.nodes.size+last.size+anchor.size+1)^3:=Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
abbrev prepareComplete : Routine 46 := sequence readCompleteInput
  (sequence readCompleteNodes (sequence readCompleteHeader startComplete))
theorem prepareComplete_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat)
    (fits : last≤ vista.nodes.size) :
    ∃ time ≤ 10000*((completeInputWord vista weights anchor last).length+1)^4,
      Executes prepareComplete (inputStore 46 (completeInputWord vista weights anchor last)) time
        (completeFile vista weights anchor last 0 vista.nodes.size true) := by
  obtain ⟨readTime,readBound,a⟩:=readCompleteInput_executes vista weights anchor last
  obtain ⟨nodesTime,nodesBound,b⟩:=readCompleteNodes_executes vista weights anchor last
  obtain ⟨headerTime,headerBound,c⟩:=readCompleteHeader_executes vista weights anchor last
  obtain ⟨startTime,startBound,d⟩:=startComplete_executes vista weights anchor last fits
  let L:=(completeInputWord vista weights anchor last).length+1
  have inputSize:=completeInputWord_length vista weights anchor last
  have nodesLength : ((Encoding.array Encoding.node).encode vista.nodes).length≤(Encoding.vista.encode vista).length := by
    change _≤(((Encoding.array Encoding.node).encode vista.nodes)++Encoding.natural.encode vista.bottom).length
    simp only [List.length_append];omega
  have nodeCount:=Encoding.array_size_le_length Encoding.node vista.nodes
    (by intro node _;exact Encoding.node_positive_length node)
  have positive : 1≤ L := by dsimp only [L];omega
  have one : 1≤ L^4:=Nat.one_le_pow _ _ positive
  have readLimit : readTime≤100*L^4:=readBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by decide)))
  have nodesLimit : nodesTime≤3900*L^4:=nodesBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [L];omega) 4))
  have headerLimit : headerTime≤2000*L^4:=headerBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [L];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have startLimit : startTime≤2200*L^4:=startBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [L];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  change readTime+1+(nodesTime+1+(headerTime+1+startTime))≤10000*L^4
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
abbrev completeRaw : Routine 46 := sequence prepareComplete
  (sequence completeLoop (move 45 45 1 47))
theorem completeRaw_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat)
    (fits : last≤ vista.nodes.size) :
    ∃ time output,time≤84000000000000*((completeInputWord vista weights anchor last).length+1)^7 ∧
      Executes completeRaw (inputStore 46 (completeInputWord vista weights anchor last)) time output ∧
      output 1=[Executable.auditDescendants vista weights anchor last] := by
  obtain ⟨prepareTime,prepareBound,a⟩:=prepareComplete_executes vista weights anchor last fits
  obtain ⟨loopTime,loopBound,b⟩:=completeLoop_executes vista weights anchor last 0 vista.nodes.size
    (by omega) true
  simp only [Nat.zero_add,Bool.true_and,Executable.auditDescendantRange_full] at b
  let scanned:=completeFile vista weights anchor last vista.nodes.size 0
    (Executable.auditDescendants vista weights anchor last)
  have c:=move_executes 45 (45:Fin 48) 1 47 (by decide) (by decide) (by decide) scanned
    (by simp [scanned,completeFile])
  have source : scanned 45=[Executable.auditDescendants vista weights anchor last] := by simp [scanned,completeFile]
  have vacant : scanned 1=[] := by simp [scanned,completeFile]
  rw [source,vacant,List.append_nil,List.length_singleton] at c
  refine ⟨_,_,?_,a.sequence (b.sequence c),?_⟩
  · let L:=(completeInputWord vista weights anchor last).length+1
    have inputSize:=completeInputWord_length vista weights anchor last
    have nodesLength : ((Encoding.array Encoding.node).encode vista.nodes).length≤(Encoding.vista.encode vista).length := by
      change _≤(((Encoding.array Encoding.node).encode vista.nodes)++Encoding.natural.encode vista.bottom).length
      simp only [List.length_append];omega
    have nodeCount:=Encoding.array_size_le_length Encoding.node vista.nodes
      (by intro node _;exact Encoding.node_positive_length node)
    have base : ((Encoding.array Encoding.node).encode vista.nodes).length+
        ((Encoding.array Encoding.natural).encode weights).length+(last-anchor)+anchor.size+last.size+1≤ L := by
      dsimp only [L];omega
    have nodes : vista.nodes.size≤ L := by dsimp only [L];omega
    have raised:=Nat.mul_le_mul_left 82000000000000 (Nat.pow_le_pow_left base 6)
    have total:=Nat.mul_le_mul nodes (Nat.add_le_add_right raised 2)
    have loopLimit : loopTime≤82000000000000*L^7+2*L+1 := by
      have combined:=loopBound.trans (Nat.add_le_add_right total 1)
      have expand : L*(82000000000000*L^6+2)+1=82000000000000*L^7+2*L+1 := by ring
      rwa [expand] at combined
    have positive : 1≤ L := by dsimp only [L];omega
    have fourth : L^4≤ L^7:=Nat.pow_le_pow_right positive (by decide)
    have linear : L≤ L^7:=Nat.le_self_pow (by decide) _
    have one : 1≤ L^7:=Nat.one_le_pow _ _ positive
    change prepareTime≤10000*L^4 at prepareBound
    change prepareTime+1+(loopTime+1+10)≤84000000000000*L^7
    omega
  · simp
abbrev complete : Routine 46 := isolate completeRaw
def completeCoefficient : Nat := 4200000000000000
theorem complete_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat)
    (fits : last≤ vista.nodes.size) :
    ∃ time≤ completeCoefficient*((completeInputWord vista weights anchor last).length+1)^7,
      Executes complete (inputStore 46 (completeInputWord vista weights anchor last)) time
        (outputStore 46 [Executable.auditDescendants vista weights anchor last]) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista weights anchor last fits
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have ran' : Machine.run (step completeRaw.program) rawTime
      (initial completeRaw.program (completeInputWord vista weights anchor last))=some finish := ran
  have growth:=run_dataLength (initial completeRaw.program (completeInputWord vista weights anchor last))
    finish rawTime ran'
  rw [initial_dataLength] at growth
  have registerBound (r:Fin 48) :
      (rawOutput r).length≤(completeInputWord vista weights anchor last).length+rawTime := by
    rw [←stored]
    have part : (finish.store r).length≤ finish.dataLength :=
      Finset.single_le_sum (f:=fun i=>(finish.store i).length)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ r)
    exact part.trans growth
  obtain ⟨clearTime,clearBound,clean⟩:=clearRegisters_executes (workRegisters 46) rawOutput
    ((completeInputWord vista weights anchor last).length+rawTime) registerBound
  have final : clearedStore (workRegisters 46) rawOutput=
      outputStore 46 [Executable.auditDescendants vista weights anchor last] := by
    funext r
    by_cases output:r=1
    · subst r;simpa [clearedStore,workRegisters,outputStore] using result
    · simp [clearedStore,workRegisters,outputStore,output]
  rw [final] at clean
  have raw : Executes completeRaw (inputStore 46 (completeInputWord vista weights anchor last)) rawTime rawOutput :=
    ⟨finish,ran,halted,stored⟩
  refine ⟨_,?_,raw.sequence clean⟩
  have workCount : (workRegisters 46).length≤48 :=
    (List.length_filter_le _ _).trans_eq (by simp)
  have cleanup:=clearBound.trans
    (Nat.mul_le_mul_right ((completeInputWord vista weights anchor last).length+rawTime+2) workCount)
  let L:=(completeInputWord vista weights anchor last).length+1
  have linear : L≤ L^7:=Nat.le_self_pow (by decide) _
  have one : 1≤ L^7:=Nat.one_le_pow _ _ (by dsimp only [L];omega)
  change rawTime≤84000000000000*L^7 at rawBound
  change rawTime+1+clearTime≤4200000000000000*L^7
  dsimp only [L] at linear one rawBound ⊢
  omega
theorem complete_halts (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat)
    (fits : last≤ vista.nodes.size) :
    ∃ time finish,time≤ completeCoefficient*((completeInputWord vista weights anchor last).length+1)^7 ∧
      HaltsAt complete.program (completeInputWord vista weights anchor last) time finish ∧
      finish.store 1=[Executable.auditDescendants vista weights anchor last] := by
  obtain ⟨time,bound,finish,ran,halted,stored⟩:=complete_executes vista weights anchor last fits
  exact ⟨time,finish,bound,⟨ran,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
variable {extra : Nat}
def AddWorkspace.header (w : AddWorkspace extra) : FullListWorkspace (extra+3) :=
  (⟨![0,4,6,18,17,7,1,2,8,3,5,9,10,11,12,13,19],by decide⟩ : Fin 17 ↪ Fin 20).trans w
def headerScratch : List (Fin 20) := [6,7,8,9,10,11,12,13,17,18,19]
theorem readHeader_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (edges : List (Nat×Nat)) (suffix tail : List Bool)
    (source : store (w 0)=(Encoding.list edgeCodec).encode edges++suffix)
    (flag : store (w 4)=true::tail) (empty : ∀ j∈headerScratch,store (w j)=[]) :
    ∃ time ≤ 1820*((store (w 0)).length+1)^3,
      Executes (readListHeader (extra+3) w.header) store time
        (Function.update (Function.update store (w 0) (Encoding.sequence edgeCodec edges++suffix))
          (w 17) (List.replicate edges.length true)) := by
  apply readListHeader_canonical (extra+3) w.header store true tail flag
  · intro j member
    fin_cases j <;> simp_all [AddWorkspace.header,headerScratch]
  · intro edge
    simp [edgeCodec,Encoding.product,Encoding.natural_length]
  · exact source
def initializePending (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (discardBit (w 4))
    (sequence (DagValidation.emptyFlag (w 2) (w 4))
      (branchRoutine (w 4) (pushBit (w 4) false) (pushBit (w 4) true)))
theorem initializePending_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (count : Nat) (tail : List Bool) (increment : store (w 2)=count.bits) (flag : store (w 4)=true::tail) :
    ∃ time ≤ 8, Executes (initializePending extra w) store time
      (Function.update store (w 4) (decide (count≠0)::tail)) := by
  have discarding:=discardBit_executes (w 4) store
  rw [flag,List.tail_cons] at discarding
  let clean:=Function.update store (w 4) tail
  have testing:=DagValidation.emptyFlag_executes (w 2) (w 4) clean
  have sourceAt : clean (w 2)=count.bits := by simp [clean,w.injective.eq_iff,increment]
  have flagAt : clean (w 4)=tail := by simp [clean]
  rw [sourceAt,flagAt] at testing
  have bitsEmpty : count.bits=[] ↔ count=0 := by simpa only [Nat.zero_bits] using bits_eq_iff count 0
  simp only [bitsEmpty] at testing
  by_cases zero : count=0
  · subst count
    simp only [Nat.zero_bits,DagValidation.emptyFlagCost,if_true,decide_true] at testing
    have pushing:=pushBit_executes (w 4) false clean
    simp only [clean,Function.update_self,Function.update_idem] at pushing
    have restoring : Function.update (Function.update clean (w 4) (true::tail)) (w 4) tail=clean := by
      simp [clean]
    have branch:=branch_executes_true (w 4) (pushBit (w 4) false) (pushBit (w 4) true)
      (Function.update clean (w 4) (true::tail)) _ tail 1 (by simp) (by rw [restoring];exact pushing)
    have combined:=discarding.sequence (testing.sequence branch)
    exact ⟨7,by decide,combined⟩
  · have nonempty : count.bits≠[] := fun same=>zero (bitsEmpty.mp same)
    simp only [zero,decide_false,DagValidation.emptyFlagCost,nonempty,if_false] at testing
    have pushing:=pushBit_executes (w 4) true clean
    simp only [clean,Function.update_self,Function.update_idem] at pushing
    have restoring : Function.update (Function.update clean (w 4) (false::tail)) (w 4) tail=clean := by
      simp [clean]
    have branch:=branch_executes_false (w 4) (pushBit (w 4) false) (pushBit (w 4) true)
      (Function.update clean (w 4) (false::tail)) _ tail 1 (by simp) (by rw [restoring];exact pushing)
    have combined:=discarding.sequence (testing.sequence branch)
    exact ⟨8,by decide,by simpa only [initializePending,zero,ne_eq,not_false_eq_true,decide_true] using combined⟩
end Counting.StackMachine.DagUpdate
end


