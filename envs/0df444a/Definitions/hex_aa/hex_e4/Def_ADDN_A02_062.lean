-- Prove2me | Definitions.hex_aa.hex_e4.Def_ADDN_A02_062
-- name    : ADDN_A02_062
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:29.471747+00:00
-- url     : https://prove2.me/theorems/aae4d9dd-bedb-5c48-8b1b-9c14e8878116
-- title:
--   ADDN library part A02_062
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.NetworkVistaDegree`, `Counting.NetworkVistaBundleSelect`, `Counting.NetworkVistaBundle`, `Counting.StackRealizabilityVistaBudget` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_042`, `Definitions.Def_ADDN_A01_051`, `Definitions.Def_ADDN_A01_060`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_a6.hex_c6.Def_ADDN_A01_042
import Definitions.hex_c2.hex_51.Def_ADDN_A01_051
import Definitions.hex_5a.hex_f1.Def_ADDN_A01_060
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def sumRoles : Fin 21 ↪ Fin 22 where
  toFun i:=⟨i.val,by have:=i.isLt;omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 22=>r.val) same
def rowTotal : Routine 20 := sequence (ofProgram (ListPrograms.copyProgram 19 21 17 4))
  (sequence (pushBit 1 true)
    (sequence (relocate RealizabilityCheck.countsPrefix sumRoles)
      (sequence (clear 0) (clear 1))))
theorem rowTotal_executes (store:Store 20) (row:Array Nat)
    (source:store 21=(Encoding.array Encoding.natural).encode row)
    (work:∀r:Fin 22,r≠21 → store r=[]) :
    ∃time ≤ 2100*((store 21).length+1)^3,
      Executes rowTotal store time (Function.update store 19 row.toList.sum.bits) := by
  have copying:=copy_executes 19 (21:Fin 22) 17 4 (by decide) (by decide) (by decide) store (work 4 (by decide))
  rw [work 17 (by decide),List.append_nil] at copying
  let copied:=Function.update store 17 (store 21)
  have pushing:=pushBit_executes (1:Fin 22) true copied
  rw [show copied 1=[] by simp [copied,work]] at pushing
  let ready:=Function.update copied 1 [true]
  let localStore:=ready ∘ sumRoles
  have empty (i:Fin 21) (n1:i≠1) (n17:i≠17):localStore i=[]:=by
    have r1:sumRoles i≠1:=by intro same;apply n1;apply Fin.ext;exact congrArg (fun r:Fin 22=>r.val) same
    have r17:sumRoles i≠17:=by intro same;apply n17;apply Fin.ext;exact congrArg (fun r:Fin 22=>r.val) same
    have r21:sumRoles i≠21:=by
      intro same
      have value:=congrArg (fun r:Fin 22=>r.val) same
      change i.val=21 at value
      have:=i.isLt
      omega
    simp [localStore,ready,copied,r1,r17,work _ r21]
  obtain ⟨sumTime,sumBound,sumRun⟩:=RealizabilityCheck.countsPrefix_executes localStore true []
    (by simp [localStore,sumRoles,ready])
    (by intro i small n1;exact empty i n1 (by intro same;subst i;norm_num at small))
    (empty 18 (by decide) (by decide)) (empty 20 (by decide) (by decide))
    0 (by simpa using empty 19 (by decide) (by decide)) row.toList []
    (by simp [localStore,sumRoles,ready,copied,source,Encoding.array,Encoding.transport])
  let summed:=Function.update (Function.update (Function.update (Function.update ready 17 [])
    0 (List.replicate row.size true)) 19 row.toList.sum.bits)
      1 [RealizabilityCheck.positiveCounts row.toList]
  have summing:Executes (relocate RealizabilityCheck.countsPrefix sumRoles) ready sumTime summed:=by
    apply relocate_executes_frame RealizabilityCheck.countsPrefix sumRoles ready summed localStore
      (RealizabilityCheck.countsPrefixStore localStore true [] [] 0 row.toList) sumTime rfl
    · intro i
      fin_cases i <;> simp [summed,RealizabilityCheck.countsPrefixStore,localStore,sumRoles]
    · intro r outside
      have n0:r≠0:=by simpa [sumRoles] using (outside 0).symm
      have n1:r≠1:=by simpa [sumRoles] using (outside 1).symm
      have n17:r≠17:=by simpa [sumRoles] using (outside 17).symm
      have n19:r≠19:=by simpa [sumRoles] using (outside 19).symm
      simp [summed,n0,n1,n17,n19]
    · exact sumRun
  have clearCount:=clear_executes (0:Fin 22) summed
  rw [show summed 0=List.replicate row.size true by simp [summed],List.length_replicate] at clearCount
  have clearFlag:=clear_executes (1:Fin 22) (Function.update summed 0 [])
  rw [show Function.update summed 0 [] 1=[RealizabilityCheck.positiveCounts row.toList] by simp [summed]] at clearFlag
  have final:Function.update (Function.update summed 0 []) 1 []=Function.update store 19 row.toList.sum.bits:=by
    funext r
    fin_cases r <;> simp [summed,ready,copied,work]
  rw [final] at clearFlag
  have sizeBound:row.size≤(store 21).length:=by
    rw [source]
    exact Encoding.array_size_le_length _ _ (by intro value _;rw [Encoding.natural_length];omega)
  have sourceSame:localStore 17=store 21:=by simp [localStore,sumRoles,ready,copied]
  rw [sourceSame,Nat.size_zero,Nat.add_zero] at sumBound
  have linear:(store 21).length+1≤((store 21).length+1)^3:=Nat.le_self_pow (by decide) _
  refine ⟨_,?_,copying.sequence (pushing.sequence (summing.sequence (clearCount.sequence clearFlag)))⟩
  simp only [List.length_cons,List.length_nil] at *
  omega
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
open Routine
def selectBundle : Routine 14 := branchNonempty 5 emitBundle (skip 14)
def selectedBundleStore (store:Store 14) : Store 14 :=
  if (store 5).isEmpty then store else emitBundleStore store
theorem selectBundle_executes (store:Store 14) (e8:store 8=[]) (e9:store 9=[]) :
    ∃time ≤ 7*(store 0).length+9*(store 5).length+18,
      Executes selectBundle store time (selectedBundleStore store) := by
  cases amount:store 5 with
  | nil=>
    refine ⟨1,by omega,?_⟩
    simpa [selectBundle,selectedBundleStore,amount] using
      branchNonempty_empty (5:Fin 16) emitBundle (skip 14) store store 0 amount (skip_executes store)
  | cons bit tail=>
    refine ⟨7*(store 0).length+9*(bit::tail).length+15+3,by omega,?_⟩
    simpa [selectBundle,selectedBundleStore,amount] using
      branchNonempty_cons (5:Fin 16) emitBundle (skip 14) store (emitBundleStore store) bit tail
        (7*(store 0).length+9*(store 5).length+15) amount (emitBundle_executes store e8 e9)
theorem selectedBundleStore_typed (store:Store 14) (vista:Executable.Vista) (count:Nat)
    (view:store 0=Encoding.vista.encode vista) (amount:store 5=count.bits) :
    selectedBundleStore store=
      if count=0 then store else
        Function.update (Function.update (Function.update store 5 [])
          3 (((Encoding.product Encoding.vista Encoding.natural).encode (vista,count)).reverse++store 3))
          4 (true::store 4) := by
  have empty:count.bits.isEmpty=true ↔ count=0:=by
    rw [List.isEmpty_iff]
    constructor
    · intro zero
      have value:=congrArg Encoding.value zero
      simpa only [Encoding.value_bits,Encoding.value] using value
    · intro zero;subst count;rfl
  simp only [selectedBundleStore,amount,empty,emitBundleStore,view,Encoding.product,Encoding.natural]
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine
set_option backward.isDefEq.respectTransparency false
def appendReceivedBundle : Routine 14 := sequence readArc selectBundle
def receivedBundleStore (store:Store 14) (vista:Executable.Vista) (count:Nat) : Store 14 :=
  if count=0 then store else
    Function.update (Function.update store
      3 (((Encoding.product Encoding.vista Encoding.natural).encode (vista,count)).reverse++store 3))
      4 (true::store 4)
theorem appendReceivedBundle_executes (store:Store 14) (vista:Executable.Vista)
    (row:Array Nat) (index:Fin row.size)
    (view:store 0=Encoding.vista.encode vista)
    (source:store 1=(Encoding.array Encoding.natural).encode row)
    (position:(store 2).length=index.val)
    (empty:∀r:Fin 16,r∈({5,6,7,8,9,10,11,12}:Finset (Fin 16)) → store r=[]) :
    ∃time ≤ 80*((store 0).length+(store 1).length+(store 2).length+1),
      Executes appendReceivedBundle store time (receivedBundleStore store vista row[index.val]) := by
  obtain ⟨readTime,readBound,reading⟩:=readArc_executes store row index source position empty
  let parsed:=Function.update store 5 row[index.val].bits
  obtain ⟨selectTime,selectBound,selecting⟩:=selectBundle_executes parsed
    (by simp [parsed,empty 8 (by decide)]) (by simp [parsed,empty 9 (by decide)])
  have selected:=selectedBundleStore_typed parsed vista row[index.val]
    (by simp [parsed,view]) (by simp [parsed])
  have final:selectedBundleStore parsed=receivedBundleStore store vista row[index.val]:=by
    rw [selected]
    by_cases zero:row[index.val]=0
    · simp [receivedBundleStore,zero,parsed,←empty 5 (by decide)]
    · funext r
      by_cases n3:r=3 <;> by_cases n4:r=4 <;> by_cases n5:r=5 <;>
        simp [receivedBundleStore,zero,parsed,n3,n4,n5,empty 5 (by decide)]
  rw [final] at selecting
  have amountLength:row[index.val].size≤(store 1).length:=by
    have bound:=Encoding.array_member_length_le Encoding.natural row row[index.val] (by simp)
    rw [Encoding.natural_length] at bound
    rw [source]
    omega
  have sameView:parsed 0=store 0:=by simp [parsed]
  have amount:parsed 5=row[index.val].bits:=by simp [parsed]
  rw [sameView,amount,Encoding.bits_length] at selectBound
  refine ⟨readTime+1+selectTime,?_,reading.sequence selecting⟩
  omega
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.VistaComplement
open EncodingPrograms
theorem fieldReaderCost_le (coefficient exponent source piece total : Nat)
    (coefficientBound : coefficient ≤ 4000) (exponentBound : exponent ≤ 4)
    (sourceBound : source ≤ total) (pieceBound : piece ≤ total) :
    Complexity.polynomial coefficient exponent source+2*piece+2 ≤ 4002*(total+1)^4 := by
  have positive : 1 ≤ total+1 := by omega
  have power : (source+1)^exponent ≤ (total+1)^4 :=
    (Nat.pow_le_pow_left (by omega) exponent).trans (Nat.pow_le_pow_right positive exponentBound)
  have product := Nat.mul_le_mul coefficientBound power
  have linear : total+1 ≤ (total+1)^4 := Nat.le_self_pow (by decide) _
  unfold Complexity.polynomial
  omega
theorem vistaParser_coefficient : DagParser.vista.coefficient ≤ 4000 := by decide
theorem vistaParser_degree : DagParser.vista.exponent ≤ 4 := by decide
theorem naturalParser_coefficient : DagParser.natural.coefficient ≤ 4000 := by decide
theorem naturalParser_degree : DagParser.natural.exponent ≤ 4 := by decide
theorem naturalsParser_coefficient : DagParser.naturals.coefficient ≤ 4000 := by decide
theorem naturalsParser_degree : DagParser.naturals.exponent ≤ 4 := by decide
end Counting.StackMachine.VistaComplement
end


