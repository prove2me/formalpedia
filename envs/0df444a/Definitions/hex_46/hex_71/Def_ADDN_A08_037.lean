-- Prove2me | Definitions.hex_46.hex_71.Def_ADDN_A08_037
-- name    : ADDN_A08_037
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:16:35.164168+00:00
-- url     : https://prove2.me/theorems/4671c07a-b6a5-50dd-aed8-33de64e72aed
-- title:
--   ADDN library part A08_037
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagMapIntern`, `Counting.StackDagImportStep`, `Counting.StackDagImportLoop`, `Counting.StackDagImportNodes` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A07_025`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_59.hex_9e.Def_ADDN_A07_025

section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def mapIntern : Routine 94 := sequence mapNode
  (sequence (move 93 0 67 4) (sequence (move 93 1 68 4) (sequence (move 93 3 1 4)
    (sequence (ofProgram (ListPrograms.copyProgram 93 64 0 4))
      (sequence internNode (sequence (clear 0) (sequence (clear 1)
        (sequence (move 93 2 65 4) (sequence (move 93 3 66 4)
          (sequence (move 93 67 0 4) (move 93 68 1 4)))))))))))
def mapInternBudget (mapping : Array Nat) (pool : Array Executable.Node)
    (node : Executable.Node) (suffix : List Bool) : Nat :=
  let mapped := Executable.referenceMap mapping node
  let result := Executable.intern pool mapped
  let M := ((Encoding.array Encoding.natural).encode mapping).length
  let P := ((Encoding.array Encoding.node).encode pool).length
  let Q := (Encoding.node.encode mapped).length
  30000000000*((Encoding.node.encode node).length+suffix.length+M+1)^7+
  8000*(P+Q+1)^4+12*suffix.length+12*M+7*Q+6*P+
  6*((Encoding.array Encoding.node).encode result.1).length+6*result.2.bits.length+43
theorem mapIntern_executes (store : Store 94) (mapping : Array Nat) (pool : Array Executable.Node)
    (node : Executable.Node) (suffix : List Bool)
    (source : store 0=Encoding.node.encode node++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 68 → r≠64 → store r=[]) :
    ∃ time ≤ mapInternBudget mapping pool node suffix,
      Executes mapIntern store time
        (Function.update (Function.update (Function.update store 0 suffix) 65
          ((Encoding.array Encoding.node).encode (Executable.intern pool (Executable.referenceMap mapping node)).1))
          66 (Executable.intern pool (Executable.referenceMap mapping node)).2.bits) := by
  let target := Executable.referenceMap mapping node
  let result := Executable.intern pool target
  let mappingCode := (Encoding.array Encoding.natural).encode mapping
  let poolCode := (Encoding.array Encoding.node).encode pool
  let nodeCode := Encoding.node.encode target
  let resultCode := (Encoding.array Encoding.node).encode result.1
  obtain ⟨mapTime,mapBound,mapRun⟩ := mapNode_executes store mapping node suffix source mappingAt (by
    intro r lower upper
    exact empty r lower (by omega) (by intro eq;subst r;norm_num at upper))
  let mapped := Function.update (Function.update store 0 suffix) 3 nodeCode
  have saveSuffix := move_executes 93 (0:Fin 96) 67 4 (by decide) (by decide) (by decide)
    mapped (by simp [mapped,empty])
  have suffixValue : mapped 0=suffix := by simp [mapped]
  have suffixEmpty : mapped 67=[] := by simp [mapped,empty]
  rw [suffixValue,suffixEmpty,List.append_nil] at saveSuffix
  let suffixSaved := Function.update (Function.update mapped 67 suffix) 0 []
  have saveMapping := move_executes 93 (1:Fin 96) 68 4 (by decide) (by decide) (by decide)
    suffixSaved (by simp [suffixSaved,mapped,empty])
  have mappingValue : suffixSaved 1=mappingCode := by simp [suffixSaved,mapped,mappingAt,mappingCode]
  have mappingEmpty : suffixSaved 68=[] := by simp [suffixSaved,mapped,empty]
  rw [mappingValue,mappingEmpty,List.append_nil] at saveMapping
  let mappingSaved := Function.update (Function.update suffixSaved 68 mappingCode) 1 []
  have moveNode := move_executes 93 (3:Fin 96) 1 4 (by decide) (by decide) (by decide)
    mappingSaved (by simp [mappingSaved,suffixSaved,mapped,empty])
  have nodeValue : mappingSaved 3=nodeCode := by simp [mappingSaved,suffixSaved,mapped]
  have queryEmpty : mappingSaved 1=[] := by simp [mappingSaved]
  rw [nodeValue,queryEmpty,List.append_nil] at moveNode
  let nodeReady := Function.update (Function.update mappingSaved 1 nodeCode) 3 []
  have copyPool := copy_executes 93 (64:Fin 96) 0 4 (by decide) (by decide) (by decide)
    nodeReady (by simp [nodeReady,mappingSaved,suffixSaved,mapped,empty])
  have poolValue : nodeReady 64=poolCode := by simp [nodeReady,mappingSaved,suffixSaved,mapped,poolAt,poolCode]
  have sourceEmpty : nodeReady 0=[] := by simp [nodeReady,mappingSaved,suffixSaved]
  rw [poolValue,sourceEmpty,List.append_nil] at copyPool
  let ready := Function.update nodeReady 0 poolCode
  obtain ⟨internTime,internBound,internRun⟩ := internNode_executes ready pool target
    (by rfl) (by simp [ready,nodeReady,nodeCode]) (by
      intro r lower upper
      have n0 : r≠0:=fun e=>by subst e;exact absurd lower (by decide)
      have n1 : r≠1:=fun e=>by subst e;exact absurd lower (by decide)
      have n64 : r≠64:=fun e=>by subst e;exact absurd upper (by decide)
      have n67 : r≠67:=fun e=>by subst e;exact absurd upper (by decide)
      have n68 : r≠68:=fun e=>by subst e;exact absurd upper (by decide)
      by_cases r3 : r=3
      · subst r3;simp [ready,nodeReady]
      simp only [ready,nodeReady,mappingSaved,suffixSaved,mapped,Function.update_of_ne n0,Function.update_of_ne n1,
        Function.update_of_ne n67,Function.update_of_ne n68,Function.update_of_ne r3]
      exact empty r lower (by omega) n64)
  let interned := Function.update (Function.update ready 2 resultCode) 3 result.2.bits
  have erasePool := clear_executes (0:Fin 96) interned
  have oldPool : interned 0=poolCode := by simp [interned,ready]
  rw [oldPool] at erasePool
  let noPool := Function.update interned 0 []
  have eraseNode := clear_executes (1:Fin 96) noPool
  have oldNode : noPool 1=nodeCode := by simp [noPool,interned,ready,nodeReady]
  rw [oldNode] at eraseNode
  let cleared := Function.update noPool 1 []
  have outputPool := move_executes 93 (2:Fin 96) 65 4 (by decide) (by decide) (by decide)
    cleared (by simp [cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,mapped,empty])
  have nextPool : cleared 2=resultCode := by simp [cleared,noPool,interned]
  have outputPoolEmpty : cleared 65=[] := by
    simp [cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,mapped,empty]
  rw [nextPool,outputPoolEmpty,List.append_nil] at outputPool
  let poolOutput := Function.update (Function.update cleared 65 resultCode) 2 []
  have outputIndex := move_executes 93 (3:Fin 96) 66 4 (by decide) (by decide) (by decide)
    poolOutput (by simp [poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,mapped,empty])
  have nextIndex : poolOutput 3=result.2.bits := by simp [poolOutput,cleared,noPool,interned]
  have outputIndexEmpty : poolOutput 66=[] := by
    simp [poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,mapped,empty]
  rw [nextIndex,outputIndexEmpty,List.append_nil] at outputIndex
  let indexOutput := Function.update (Function.update poolOutput 66 result.2.bits) 3 []
  have restoreSuffix := move_executes 93 (67:Fin 96) 0 4 (by decide) (by decide) (by decide)
    indexOutput (by simp [indexOutput,poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,mapped,empty])
  have savedSuffix : indexOutput 67=suffix := by
    simp [indexOutput,poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved]
  have suffixTarget : indexOutput 0=[] := by simp [indexOutput,poolOutput,cleared,noPool]
  rw [savedSuffix,suffixTarget,List.append_nil] at restoreSuffix
  let suffixRestored := Function.update (Function.update indexOutput 0 suffix) 67 []
  have restoreMapping := move_executes 93 (68:Fin 96) 1 4 (by decide) (by decide) (by decide)
    suffixRestored (by simp [suffixRestored,indexOutput,poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,mapped,empty])
  have savedMapping : suffixRestored 68=mappingCode := by
    simp [suffixRestored,indexOutput,poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved]
  have mappingTarget : suffixRestored 1=[] := by simp [suffixRestored,indexOutput,poolOutput,cleared]
  rw [savedMapping,mappingTarget,List.append_nil] at restoreMapping
  have final : Function.update (Function.update suffixRestored 1 mappingCode) 68 []=
      Function.update (Function.update (Function.update store 0 suffix) 65 resultCode) 66 result.2.bits := by
    funext r
    by_cases r68:r=68
    · subst r68;simp [empty 68 (by decide) (by decide) (by decide)]
    by_cases r67:r=67
    · subst r67;simp [suffixRestored,empty 67 (by decide) (by decide) (by decide)]
    by_cases r3:r=3
    · subst r3;simp [suffixRestored,indexOutput,empty 3 (by decide) (by decide) (by decide)]
    by_cases r2:r=2
    · subst r2;simp [suffixRestored,indexOutput,poolOutput,empty 2 (by decide) (by decide) (by decide)]
    by_cases r1:r=1
    · subst r1;simp [mappingAt,mappingCode]
    by_cases r0:r=0
    · subst r0;simp [suffixRestored]
    by_cases r65:r=65
    · subst r65;simp [suffixRestored,indexOutput,poolOutput]
    by_cases r66:r=66
    · subst r66;simp [suffixRestored,indexOutput]
    simp only [suffixRestored,indexOutput,poolOutput,cleared,noPool,interned,ready,nodeReady,mappingSaved,suffixSaved,
      mapped,Function.update_of_ne r68,Function.update_of_ne r67,Function.update_of_ne r3,Function.update_of_ne r2,
      Function.update_of_ne r1,Function.update_of_ne r0,Function.update_of_ne r65,Function.update_of_ne r66]
  rw [final] at restoreMapping
  refine ⟨_,?_,mapRun.sequence (saveSuffix.sequence (saveMapping.sequence (moveNode.sequence
    (copyPool.sequence (internRun.sequence (erasePool.sequence (eraseNode.sequence
      (outputPool.sequence (outputIndex.sequence (restoreSuffix.sequence restoreMapping))))))))))⟩
  have readyPool : ready 0=poolCode := by simp [ready]
  have readyNode : ready 1=nodeCode := by simp [ready,nodeReady]
  rw [readyPool,readyNode] at internBound
  rw [source,mappingAt,List.length_append] at mapBound
  dsimp only [mapInternBudget]
  dsimp only [poolCode,nodeCode,mappingCode,resultCode,result,target] at internBound ⊢
  omega
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
def step : Routine 94 := sequence readImportNode (sequence mapIntern commitNode)
def stepBudget (mapping : Array Nat) (pool : Array Executable.Node) (node : Executable.Node)
    (sourceLength : Nat) : Nat :=
  let result := Executable.intern pool (Executable.referenceMap mapping node)
  2100*(sourceLength+1)^3+mapInternBudget mapping pool node []+
    commitBudget mapping pool result.1 result.2+2
def stepped (store : Store 94) (mapping : Array Nat) (pool : Array Executable.Node)
    (node : Executable.Node) (suffix : List Bool) : Store 94 :=
  let result := Executable.intern pool (Executable.referenceMap mapping node)
  Function.update (Function.update (Function.update (Function.update store 70 suffix)
    1 ((Encoding.array Encoding.natural).encode (mapping.push result.2)))
    64 ((Encoding.array Encoding.node).encode result.1)) 72 (List.replicate (mapping.size+1) true)
theorem step_executes (store : Store 94) (mapping : Array Nat) (pool : Array Executable.Node)
    (node : Executable.Node) (suffix : List Bool)
    (source : store 70=Encoding.node.encode node++suffix) (status : store 71=[true])
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (counter : store 72=List.replicate mapping.size true) (zero : store 0=[])
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 68 → r≠64 → store r=[]) :
    ∃ time ≤ stepBudget mapping pool node (store 70).length,
      Executes step store time (stepped store mapping pool node suffix) := by
  obtain ⟨readTime,readBound,readRun⟩ := readImportNode_executes store node suffix source status zero
    (fun r lower upper=>empty r lower (by omega) (by intro eq;subst r;norm_num at upper))
  let read := Function.update (Function.update store 70 suffix) 0 (Encoding.node.encode node)
  have readEmpty (r : Fin 96) (lower : 2 ≤ r.val) (upper : r.val ≤ 68) (different : r≠64) : read r=[] := by
    have n0 : r≠0 := by intro eq;subst r;norm_num at lower
    have n70 : r≠70 := by intro eq;subst r;norm_num at upper
    simp [read,n0,n70,empty r lower upper different]
  obtain ⟨mapTime,mapBound,mapRun⟩ := mapIntern_executes read mapping pool node []
    (by simp [read]) (by simp [read,mappingAt]) (by simp [read,poolAt]) readEmpty
  let result := Executable.intern pool (Executable.referenceMap mapping node)
  let mapped := Function.update (Function.update (Function.update read 0 []) 65
    ((Encoding.array Encoding.node).encode result.1)) 66 result.2.bits
  obtain ⟨commitTime,commitBound,commitRun⟩ := commitNode_executes mapped mapping pool result.1 result.2
    (by simp [mapped,read,mappingAt]) (by simp [mapped,read,poolAt])
    (by simp [mapped]) (by simp [mapped]) (by simp [mapped,read,counter]) (by
      intro r lower upper
      have n0 : r≠0 := by intro eq;subst r;norm_num at lower
      have n65 : r≠65 := by intro eq;subst r;norm_num at upper
      have n66 : r≠66 := by intro eq;subst r;norm_num at upper
      simp [mapped,n0,n65,n66,readEmpty r lower (by omega) (by intro eq;subst r;norm_num at upper)])
  have final : committed mapped mapping result.1 result.2=stepped store mapping pool node suffix := by
    funext r
    fin_cases r <;> simp [committed,mapped,read,stepped,result,zero,empty]
  rw [final] at commitRun
  refine ⟨_,?_,readRun.sequence (mapRun.sequence commitRun)⟩
  dsimp only [stepBudget]
  dsimp only [result] at commitBound
  omega
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def advance (state : Array Executable.Node × Array Nat) (node : Executable.Node) :
    Array Executable.Node × Array Nat :=
  let result := Executable.intern state.1 (Executable.referenceMap state.2 node)
  (result.1,state.2.push result.2)
def loopBudget (mapping : Array Nat) (pool : Array Executable.Node) :
    List Executable.Node → Nat → Nat
  | [],_ => 1
  | node::nodes,L =>
      let next := advance (pool,mapping) node
      stepBudget mapping pool node L+2+loopBudget next.2 next.1 nodes L
abbrev loop : Routine 94 := forEach 73 step
def imported (store : Store 94) (mapping : Array Nat) (pool : Array Executable.Node)
    (nodes : List Executable.Node) (suffix : List Bool) : Store 94 :=
  let result := nodes.foldl advance (pool,mapping)
  Function.update (Function.update (Function.update (Function.update (Function.update store
    70 suffix) 1 ((Encoding.array Encoding.natural).encode result.2))
    64 ((Encoding.array Encoding.node).encode result.1))
    72 (List.replicate result.2.size true)) 73 []
theorem stepBudget_source_mono (mapping : Array Nat) (pool : Array Executable.Node)
    (node : Executable.Node) {small large : Nat} (bound : small ≤ large) :
    stepBudget mapping pool node small ≤ stepBudget mapping pool node large := by
  unfold stepBudget
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2100 (Nat.pow_le_pow_left (by omega) 3)) _) _) _
theorem loop_executes (store : Store 94) (mapping : Array Nat) (pool : Array Executable.Node)
    (nodes : List Executable.Node) (suffix : List Bool) (L : Nat)
    (source : store 70=Encoding.sequence Encoding.node nodes++suffix)
    (status : store 71=[true])
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (counter : store 72=List.replicate mapping.size true)
    (remaining : store 73=List.replicate nodes.length true)
    (zero : store 0=[])
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 68 → r≠64 → store r=[])
    (sourceLimit : (store 70).length ≤ L) :
    ∃ time ≤ loopBudget mapping pool nodes L,
      Executes loop store time (imported store mapping pool nodes suffix) := by
  induction nodes generalizing store mapping pool with
  | nil =>
    have remainingEmpty : store 73=[] := by simpa using remaining
    have sourceAt : store 70=suffix := by simpa [Encoding.sequence] using source
    obtain ⟨ran,halted⟩ := repeat_empty (73:Fin 96) step store remainingEmpty
    have final : imported store mapping pool [] suffix=store := by
      funext r
      by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r70 : r=70 <;>
        by_cases r72 : r=72 <;> by_cases r73 : r=73 <;>
        simp [imported,r1,r64,r70,r72,r73,sourceAt,remainingEmpty,counter,mappingAt,poolAt]
    exact ⟨1,by simp [loopBudget],⟨1,store⟩,ran,halted,final.symm⟩
  | cons node nodes ih =>
    let consumed := Function.update store 73 (List.replicate nodes.length true)
    have consumedEmpty (r : Fin 96) (lower : 2 ≤ r.val) (upper : r.val ≤ 68)
        (different : r≠64) : consumed r=[] := by
      have n73 : r≠73 := by intro equal;subst r;norm_num at upper
      simp [consumed,n73,empty r lower upper different]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ := step_executes
      consumed mapping pool node (Encoding.sequence Encoding.node nodes++suffix)
      (by simpa [consumed,Encoding.sequence,List.append_assoc] using source)
      (by simp [consumed,status]) (by simp [consumed,mappingAt]) (by simp [consumed,poolAt])
      (by simp [consumed,counter]) (by simp [consumed,zero]) consumedEmpty
    let next := advance (pool,mapping) node
    let middle := stepped consumed mapping pool node (Encoding.sequence Encoding.node nodes++suffix)
    have middleEmpty (r : Fin 96) (lower : 2 ≤ r.val) (upper : r.val ≤ 68)
        (different : r≠64) : middle r=[] := by
      have n1 : r≠1 := by intro equal;subst r;norm_num at lower
      have n70 : r≠70 := by intro equal;subst r;norm_num at upper
      have n72 : r≠72 := by intro equal;subst r;norm_num at upper
      simp [middle,stepped,n1,n70,n72,different,consumedEmpty r lower upper different]
    have tailSize : (middle 70).length ≤ L := by
      have inputLength : (store 70).length=(Encoding.node.encode node).length+
          (Encoding.sequence Encoding.node nodes++suffix).length := by
        rw [source]
        simp [Encoding.sequence,List.length_append]
      simp only [middle,stepped,Function.update_of_ne (show (70:Fin 96)≠72 by decide),
        Function.update_of_ne (show (70:Fin 96)≠64 by decide),
        Function.update_of_ne (show (70:Fin 96)≠1 by decide),Function.update_self]
      omega
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih middle next.2 next.1
      (by simp [middle,stepped]) (by simp [middle,stepped,consumed,status])
      (by simp [middle,stepped,next,advance]) (by simp [middle,stepped,next,advance])
      (by simp [middle,stepped,next,advance]) (by simp [middle,stepped,consumed])
      (by simp [middle,stepped,consumed,zero]) middleEmpty tailSize
    have firstRun := repeat_iteration (73:Fin 96) step store true (List.replicate nodes.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using remaining)
      bodyTime bodyFinish bodyRun bodyHalt
    have final : imported middle next.2 next.1 nodes suffix=
        imported store mapping pool (node::nodes) suffix := by
      funext r
      by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r70 : r=70 <;>
        by_cases r72 : r=72 <;> by_cases r73 : r=73 <;>
        simp [imported,List.foldl_cons,middle,stepped,consumed,next,advance,r1,r64,r70,r72,r73]
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · have inputSame : consumed 70=store 70 := by simp [consumed]
      rw [inputSame] at bodyBound
      have bounded := bodyBound.trans (stepBudget_source_mono mapping pool node sourceLimit)
      change bodyTime+2+tailTime ≤ stepBudget mapping pool node L+2+loopBudget next.2 next.1 nodes L
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def importNodes : Routine 94 := sequence (pushBit 1 false)
  (sequence readHeader (sequence loop (clear 72)))
def importNodesBudget (pool : Array Executable.Node) (nodes : List Executable.Node)
    (sourceLength : Nat) : Nat :=
  1820*(sourceLength+1)^3+loopBudget #[] pool nodes sourceLength+nodes.length+5
theorem fold_mapping_size (nodes : List Executable.Node) (state : Array Executable.Node × Array Nat) :
    (nodes.foldl advance state).2.size=state.2.size+nodes.length := by
  induction nodes generalizing state with
  | nil => simp
  | cons node nodes ih =>
    simp only [List.foldl_cons,ih,advance,Array.size_push,List.length_cons]
    omega
def importResult (store : Store 94) (pool : Array Executable.Node) (nodes : List Executable.Node)
    (suffix : List Bool) : Store 94 :=
  let result := nodes.foldl advance (pool,#[])
  Function.update (Function.update (Function.update store 70 suffix)
    1 ((Encoding.array Encoding.natural).encode result.2))
    64 ((Encoding.array Encoding.node).encode result.1)
theorem importNodes_executes (store : Store 94) (pool : Array Executable.Node)
    (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 70=(Encoding.list Encoding.node).encode nodes++suffix)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (status : store 71=[true])
    (empty : ∀ r : Fin 96,(r.val ≤ 68 ∧ r≠64) ∨ r=72 ∨ r=73 → store r=[]) :
    ∃ time ≤ importNodesBudget pool nodes (store 70).length,
      Executes importNodes store time (importResult store pool nodes suffix) := by
  have initRun := pushBit_executes (1:Fin 96) false store
  rw [empty 1 (by left;decide)] at initRun
  let mapped := Function.update store 1 [false]
  have mappedEmpty (r : Fin 96) (member : (2 ≤ r.val ∧ r.val ≤ 16) ∨ r=73) : mapped r=[] := by
    have n1 : r≠1 := by intro equal;subst r;norm_num [Fin.ext_iff] at member
    have original : store r=[] := empty r (by
      rcases member with first|last
      · left
        constructor
        · omega
        · intro eq
          subst r
          norm_num at first
      · exact Or.inr (Or.inr last))
    simp [mapped,n1,original]
  obtain ⟨headerTime,headerBound,headerRun⟩ := readHeader_executes mapped nodes suffix
    (by simp [mapped,source]) (by simp [mapped,status]) mappedEmpty
  let ready := Function.update (Function.update mapped 70 (Encoding.sequence Encoding.node nodes++suffix))
    73 (List.replicate nodes.length true)
  have readyEmpty (r : Fin 96) (lower : 2 ≤ r.val) (upper : r.val ≤ 68) (different : r≠64) : ready r=[] := by
    have n1 : r≠1 := by intro equal;subst r;norm_num at lower
    have n70 : r≠70 := by intro equal;subst r;norm_num at upper
    have n73 : r≠73 := by intro equal;subst r;norm_num at upper
    simp [ready,mapped,n1,n70,n73,empty r (Or.inl ⟨upper,different⟩)]
  have sourceBound : (ready 70).length ≤ (store 70).length := by
    simp only [ready,Function.update_of_ne (show (70:Fin 96)≠73 by decide),Function.update_self]
    rw [source]
    simp only [Encoding.list,List.length_append]
    omega
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes ready #[] pool nodes suffix (store 70).length
    (by simp [ready]) (by simp [ready,mapped,status]) (by rfl)
    (by simp [ready,mapped,poolAt]) (by simp [ready,mapped,empty]) (by simp [ready])
    (by simp [ready,mapped,empty]) readyEmpty sourceBound
  let result := nodes.foldl advance (pool,#[])
  let after := imported ready #[] pool nodes suffix
  have mapSize : result.2.size=nodes.length := by
    simpa only [Array.size_empty,Nat.zero_add] using fold_mapping_size nodes (pool,#[])
  have cleanup := clear_executes (72:Fin 96) after
  have counter : after 72=List.replicate nodes.length true := by
    simp [after,imported,←mapSize,result]
  rw [counter,List.length_replicate] at cleanup
  have final : Function.update after 72 []=importResult store pool nodes suffix := by
    funext r
    by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r70 : r=70 <;>
      by_cases r72 : r=72 <;> by_cases r73 : r=73 <;>
      simp [after,imported,ready,mapped,importResult,r1,r64,r70,r72,r73,empty]
  rw [final] at cleanup
  refine ⟨_,?_,initRun.sequence (headerRun.sequence (loopRun.sequence cleanup))⟩
  have sourceSame : mapped 70=store 70 := by simp [mapped]
  rw [sourceSame] at headerBound
  unfold importNodesBudget
  omega
theorem fold_importVista (pool : Array Executable.Node) (vista : Executable.Vista) :
    vista.nodes.toList.foldl advance (pool,#[])=Executable.importVista pool vista := by
  simp only [Executable.importVista,←Array.foldl_toList]
  rfl
theorem importNodes_executes_importVista (store : Store 94) (pool : Array Executable.Node)
    (vista : Executable.Vista) (suffix : List Bool)
    (source : store 70=(Encoding.array Encoding.node).encode vista.nodes++suffix)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (status : store 71=[true])
    (empty : ∀ r : Fin 96,(r.val ≤ 68 ∧ r≠64) ∨ r=72 ∨ r=73 → store r=[]) :
    ∃ time ≤ importNodesBudget pool vista.nodes.toList (store 70).length,
      Executes importNodes store time
        (Function.update (Function.update (Function.update store 70 suffix)
          1 ((Encoding.array Encoding.natural).encode (Executable.importVista pool vista).2))
          64 ((Encoding.array Encoding.node).encode (Executable.importVista pool vista).1)) := by
  obtain ⟨time,bound,ran⟩ := importNodes_executes store pool vista.nodes.toList suffix source poolAt status empty
  exact ⟨time,bound,by simpa only [importResult,fold_importVista] using ran⟩
end Counting.StackMachine.DagUpdate.Import
end


