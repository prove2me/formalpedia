-- Prove2me | Definitions.hex_4a.hex_1c.Def_ADDN_A02_031
-- name    : ADDN_A02_031
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:15.757215+00:00
-- url     : https://prove2.me/theorems/4a1ce903-bc3f-58d8-834e-4079354cc325
-- title:
--   ADDN library part A02_031
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackProtocolVistaTable`, `Counting.StackProtocolVistaCounts`, `Counting.StackProtocolVistaOutput`, `Counting.StackProtocolVistaComplete`, `Counting.StackNetworkComplementEntry`, `Counting.StackProtocolBottomComplete`, `Counting.StackDagNodeLabels`, `Counting.StackDagNodeAssemble`, `Counting.StackDagInternStep`, `Counting.StackDagInternLoop`, `Counting.StackDagInternScanSpec`, `Counting.StackDagInternHeader`, `Counting.StackDagInternScan`, `Counting.StackDagCanonicalSpec`, `Counting.DagKeyEncoding`, `Counting.StackDagKeyEncode` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_020`, `Definitions.Def_ADDN_A01_032`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_6e.hex_14.Def_ADDN_A01_020
import Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.ProtocolVista
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def tableWord (vista : Executable.Vista) : List Bool :=
  Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
def file (vista : Executable.Vista) (depth roots found : List Bool) : Store 50 := fun r=>
  if r=1 then [true] else if r=17 then tableWord vista else if r=20 then List.replicate vista.nodes.size true
  else if r=40 then Encoding.vista.encode vista else if r=42 then depth else if r=43 then roots
  else if r=29 then found else []
abbrev prepareTable : Routine 50 := sequence (move 49 0 40 51)
  (sequence (pushBit 1 true) AuditPrefix.prepareTable)
theorem prepareTable_executes (vista : Executable.Vista) :
    ∃ time≤ 2100*((Encoding.vista.encode vista).length+1)^3,
      Executes prepareTable (inputStore 50 (Encoding.vista.encode vista)) time (file vista [] [] []) := by
  let initial:=inputStore 50 (Encoding.vista.encode vista)
  have a:=move_executes 49 (0:Fin 52) 40 51 (by decide) (by decide) (by decide) initial rfl
  change Executes _ initial (6*(Encoding.vista.encode vista).length+4)
    (Function.update (Function.update initial 40 (Encoding.vista.encode vista++[])) 0 []) at a
  simp only [List.append_nil] at a
  let moved:=Function.update (Function.update initial 40 (Encoding.vista.encode vista)) 0 []
  have b:=pushBit_executes (1:Fin 52) true moved
  have vacant:moved 1=[] := by simp [moved,initial,inputStore]
  rw [vacant] at b
  let flagged:=Function.update moved 1 [true]
  obtain ⟨c,cbound,crun⟩:=AuditPrefix.prepareTable_executes flagged vista
    (by simp [flagged,moved]) true [] (by simp [flagged])
    (by simp [flagged,moved,initial,inputStore]) (by simp [flagged,moved,initial,inputStore])
    (by intro i member;fin_cases i <;> simp_all [flagged,moved,initial,inputStore,AuditPrefix.tableHeaderRoles])
  have target:AuditPrefix.tableFile flagged vista=file vista [] [] [] := by
    funext r;fin_cases r <;> simp [AuditPrefix.tableFile,flagged,moved,initial,inputStore,file,tableWord]
  rw [target] at crun
  have linear:(Encoding.vista.encode vista).length+1≤ ((Encoding.vista.encode vista).length+1)^3:=
    Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,a.sequence (b.sequence crun)⟩
theorem tableWord_length (vista : Executable.Vista) :
    (tableWord vista).length≤ (Encoding.vista.encode vista).length := by
  change (tableWord vista).length≤ (Encoding.natural.encode vista.nodes.size++
    Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length
  simp only [tableWord,List.length_append]
  omega
theorem readDepth_file (vista : Executable.Vista) (valid : vista.valid=true) :
    ∃ time≤ 10000*((Encoding.vista.encode vista).length+1)^4,
      Executes readDepth (file vista [] [] []) time
        (file vista (vista.node vista.bottom).level.bits [] []) := by
  obtain ⟨time,bounded,run⟩:=readDepth_executes (file vista [] [] []) vista valid true [] rfl
    (by intro r small different;fin_cases r <;> simp_all [file]) rfl rfl rfl rfl
    (Encoding.natural.encode vista.bottom) rfl rfl
  have target:Function.update (file vista [] [] []) 42 (vista.node vista.bottom).level.bits=
      file vista (vista.node vista.bottom).level.bits [] [] := by
    funext r;fin_cases r <;> simp [file]
  rw [target] at run
  exact ⟨time,bounded.trans (Nat.mul_le_mul_left 10000
    (Nat.pow_le_pow_left (Nat.add_le_add_right (tableWord_length vista) 1) 4)),run⟩
end Counting.StackMachine.ProtocolVista
end
section
namespace Counting.StackMachine.ProtocolVista
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def countRoles : Fin 36 ↪ Fin 52 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b same;exact Fin.ext (congrArg (fun r:Fin 52=>r.val) same)⟩
abbrev count (mode : AuditPrefix.HeaderMode) : Routine 50 := relocate (AuditPrefix.countAll mode) countRoles
theorem count_executes (vista : Executable.Vista) (mode : AuditPrefix.HeaderMode) (depth roots : List Bool) :
    ∃ time≤ 20000*((Encoding.vista.encode vista).length+1)^5,
      Executes (count mode) (file vista depth roots []) time
        (file vista depth roots (List.replicate (AuditPrefix.countRange vista mode 0 0 0 vista.nodes.size) true)) := by
  let store:=file vista depth roots []
  let localStore:Store 34:=store ∘ countRoles
  obtain ⟨time,bounded,run⟩:=AuditPrefix.countAll_executes mode vista localStore true [] rfl
    (by intro r small different;fin_cases r <;> simp_all [localStore,store,file,countRoles])
    rfl rfl rfl rfl rfl rfl rfl (Encoding.natural.encode vista.bottom) rfl rfl 0 0 rfl rfl
  have vacant:localStore 29=[] := rfl
  rw [vacant,List.append_nil] at run
  let amount:=AuditPrefix.countRange vista mode 0 0 0 vista.nodes.size
  have lifted:Executes (count mode) store time (file vista depth roots (List.replicate amount true)) := by
    apply relocate_executes_frame (AuditPrefix.countAll mode) countRoles _ _ _ _ time rfl _ _ run
    · intro r;fin_cases r <;> simp [localStore,store,file,countRoles,amount]
    · intro r outside
      have n29:r≠29 := by intro same;subst r;exact outside 29 rfl
      simp [store,file,n29]
  change time≤ 20000*((tableWord vista).length+Nat.size 0+Nat.size 0+1)^5 at bounded
  simp only [Nat.size_zero,Nat.add_zero] at bounded
  exact ⟨time,bounded.trans (Nat.mul_le_mul_left 20000
    (Nat.pow_le_pow_left (Nat.add_le_add_right (tableWord_length vista) 1) 5)),lifted⟩
abbrev saveRoots : Routine 50 := move 49 29 43 51
theorem saveRoots_executes (vista : Executable.Vista) (depth : List Bool) (roots : Nat) :
    Executes saveRoots (file vista depth [] (List.replicate roots true)) (6*roots+4)
      (file vista depth (List.replicate roots true) []) := by
  have run:=move_executes 49 (29:Fin 52) 43 51 (by decide) (by decide) (by decide)
    (file vista depth [] (List.replicate roots true)) rfl
  change Executes _ _ (6*(List.replicate roots true).length+4)
    (Function.update (Function.update (file vista depth [] (List.replicate roots true)) 43
      (List.replicate roots true++[])) 29 []) at run
  simp only [List.length_replicate,List.append_nil] at run
  have target:Function.update (Function.update (file vista depth [] (List.replicate roots true)) 43
      (List.replicate roots true)) 29 []=file vista depth (List.replicate roots true) [] := by
    funext r;fin_cases r <;> simp [file]
  rwa [target] at run
abbrev bothCounts : Routine 50 := sequence (count .level) (sequence saveRoots (count .leader))
theorem bothCounts_executes (vista : Executable.Vista) (depth : List Bool) :
    ∃ time≤ 41000*((Encoding.vista.encode vista).length+1)^5,
      Executes bothCounts (file vista depth [] []) time
        (file vista depth (List.replicate (Executable.levelNodes vista 0).length true)
          (List.replicate ((Executable.levelNodes vista 0).filter (fun i=>(vista.node i).leader)).length true)) := by
  obtain ⟨a,abound,arun⟩:=count_executes vista .level depth []
  rw [AuditPrefix.countRange_full_level] at arun
  have brun:=saveRoots_executes vista depth (Executable.levelNodes vista 0).length
  obtain ⟨c,cbound,crun⟩:=count_executes vista .leader depth (List.replicate (Executable.levelNodes vista 0).length true)
  rw [AuditPrefix.countRange_full_leaders] at crun
  have roots:(Executable.levelNodes vista 0).length≤ vista.nodes.size := by
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have nodes:=Encoding.vista_nodes_le_length vista
  have linear:(Encoding.vista.encode vista).length+1≤ ((Encoding.vista.encode vista).length+1)^5:=
    Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,arun.sequence (brun.sequence crun)⟩
end Counting.StackMachine.ProtocolVista
end
section
namespace Counting.StackMachine.ProtocolVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def allRootLeaders (vista : Executable.Vista) : Bool :=
  !(Executable.levelNodes vista 0).any (fun i=>!(vista.node i).leader)
def outputWord (vista : Executable.Vista) : List Bool :=
  Encoding.natural.encode (vista.node vista.bottom).level++[allRootLeaders vista]
def rootEqualityRoles : Fin 6 ↪ Fin 52 := ⟨![29,43,1,4,5,6],by decide⟩
abbrev compareRoots : Routine 50 := Compare.preservingEquality 46 rootEqualityRoles
theorem rootsEqual (vista : Executable.Vista) :
    decide (((Executable.levelNodes vista 0).filter (fun i=>(vista.node i).leader)).length=
      (Executable.levelNodes vista 0).length)=allRootLeaders vista := by
  apply Bool.eq_iff_iff.mpr
  simp [allRootLeaders,List.length_filter_eq_length_iff,List.any_eq_false]
theorem compareRoots_executes (vista : Executable.Vista) (depth : List Bool) :
    ∃ time≤ 12*(Encoding.vista.encode vista).length+13,
      Executes compareRoots
        (file vista depth (List.replicate (Executable.levelNodes vista 0).length true)
          (List.replicate ((Executable.levelNodes vista 0).filter (fun i=>(vista.node i).leader)).length true)) time
        (Function.update (file vista depth (List.replicate (Executable.levelNodes vista 0).length true)
          (List.replicate ((Executable.levelNodes vista 0).filter (fun i=>(vista.node i).leader)).length true)) 1
            [allRootLeaders vista,true]) := by
  let roots:=(Executable.levelNodes vista 0).length
  let leaders:=((Executable.levelNodes vista 0).filter (fun i=>(vista.node i).leader)).length
  let store:=file vista depth (List.replicate roots true) (List.replicate leaders true)
  have run:=Compare.preservingEquality_executes 46 rootEqualityRoles store rfl rfl rfl
  change Executes _ store (Compare.preservingCost (List.replicate leaders true) (List.replicate roots true))
    (Function.update store 1 [decide (List.replicate leaders true=List.replicate roots true),true]) at run
  simp only [List.replicate_inj,and_true,or_true] at run
  rw [rootsEqual] at run
  have bound:=Compare.preservingCost_le (List.replicate leaders true) (List.replicate roots true)
  simp only [List.length_replicate] at bound
  have leaderBound:leaders≤ roots:=List.length_filter_le _ _
  have rootsBound:roots≤ vista.nodes.size:= (List.length_filter_le _ _).trans_eq List.length_range
  have nodeBound:=Encoding.vista_nodes_le_length vista
  exact ⟨_,by omega,run⟩
abbrev emit (flag : Bool) : Routine 50 := sequence (clear 1)
  (sequence (pushBit 1 flag) (frameRoutine 49 42 1 51))
theorem emit_executes (vista : Executable.Vista) (depth : Nat) (roots leaders : List Bool) (flag : Bool) :
    ∃ output,
      Executes (emit flag) (file vista depth.bits roots leaders) (5*depth.size+9) output ∧
      output 1=Encoding.natural.encode depth++[flag] := by
  let start:=file vista depth.bits roots leaders
  have a:=clear_executes (1:Fin 52) start
  change Executes _ start 2 (Function.update start 1 []) at a
  let erased:=Function.update start 1 []
  have b:=pushBit_executes (1:Fin 52) flag erased
  change Executes _ erased 1 (Function.update erased 1 [flag]) at b
  let flagged:=Function.update erased 1 [flag]
  have c:=frame_executes_updates 49 (42:Fin 52) 1 51 (by decide) (by decide) (by decide) flagged
    (by simp [flagged,erased,start,file])
  have source:flagged 42=depth.bits := by simp [flagged,erased,start,file]
  have status:flagged 1=[flag] := by simp [flagged]
  rw [source,status] at c
  have run:=a.sequence (b.sequence c)
  rw [Encoding.bits_length] at run
  refine ⟨Function.update (Function.update flagged 42 []) 1 (Encoding.frame depth.bits++[flag]),?_,by simp [Encoding.natural]⟩
  convert run using 1
  omega
abbrev finishRoots : Routine 50 := branchRoutine 1 (emit true) (emit false)
theorem finishRoots_executes (vista : Executable.Vista) (depth : Nat) (roots leaders : List Bool) (flag : Bool) :
    ∃ output,
      Executes finishRoots (Function.update (file vista depth.bits roots leaders) 1 [flag,true])
        (5*depth.size+10) output ∧ output 1=Encoding.natural.encode depth++[flag] := by
  have popped:Function.update (Function.update (file vista depth.bits roots leaders) 1 [flag,true]) 1 [true]=
      file vista depth.bits roots leaders := by
    rw [Function.update_idem]
    exact Function.update_eq_self 1 _
  obtain ⟨output,run,result⟩:=emit_executes vista depth roots leaders flag
  cases flag with
  | false=>
    have branch:=branch_executes_false (1:Fin 52) (emit true) (emit false)
      (Function.update (file vista depth.bits roots leaders) 1 [false,true]) output [true] _ (by simp)
      (by rw [popped];exact run)
    exact ⟨output,by convert branch using 1;omega,result⟩
  | true=>
    have branch:=branch_executes_true (1:Fin 52) (emit true) (emit false)
      (Function.update (file vista depth.bits roots leaders) 1 [true,true]) output [true] _ (by simp)
      (by rw [popped];exact run)
    exact ⟨output,by convert branch using 1;omega,result⟩
end Counting.StackMachine.ProtocolVista
end
section
namespace Counting.StackMachine.ProtocolVista
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev completeRaw : Routine 50 := sequence prepareTable (sequence readDepth
  (sequence bothCounts (sequence compareRoots finishRoots)))
theorem completeRaw_executes (vista : Executable.Vista) (valid : vista.valid=true) :
    ∃ time output,time≤ 54000*((Encoding.vista.encode vista).length+1)^5 ∧
      Executes completeRaw (inputStore 50 (Encoding.vista.encode vista)) time output ∧
      output 1=outputWord vista := by
  obtain ⟨a,abound,arun⟩:=prepareTable_executes vista
  obtain ⟨b,bbound,brun⟩:=readDepth_file vista valid
  obtain ⟨c,cbound,crun⟩:=bothCounts_executes vista (vista.node vista.bottom).level.bits
  obtain ⟨d,dbound,drun⟩:=compareRoots_executes vista (vista.node vista.bottom).level.bits
  obtain ⟨output,erun,result⟩:=finishRoots_executes vista (vista.node vista.bottom).level
    (List.replicate (Executable.levelNodes vista 0).length true)
    (List.replicate ((Executable.levelNodes vista 0).filter (fun i=>(vista.node i).leader)).length true)
    (allRootLeaders vista)
  have inside:=RealizabilityVerifier.bottom_inside vista valid
  have nodeBound:=Encoding.nodeBits_le_vista vista vista.bottom inside
  have depthBound:(vista.node vista.bottom).level.size≤ (Encoding.vista.encode vista).length := by
    unfold Encoding.nodeBits at nodeBound
    omega
  let size:=(Encoding.vista.encode vista).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have linear:size≤ size^5:=Nat.le_self_pow (by decide) _
  have third:size^3≤ size^5:=Nat.pow_le_pow_right positive (by decide)
  have fourth:size^4≤ size^5:=Nat.pow_le_pow_right positive (by decide)
  have ar: a≤ 2100*size^5:=abound.trans (Nat.mul_le_mul_left 2100 third)
  have br: b≤ 10000*size^5:=bbound.trans (Nat.mul_le_mul_left 10000 fourth)
  refine ⟨_,output,?_,arun.sequence (brun.sequence (crun.sequence (drun.sequence erun))),result⟩
  change a+1+(b+1+(c+1+(d+1+(5*(vista.node vista.bottom).level.size+10))))≤ 54000*size^5
  dsimp only [size] at linear ar br ⊢
  omega
abbrev complete : Routine 50 := isolate completeRaw
theorem complete_executes (vista : Executable.Vista) (valid : vista.valid=true) :
    ∃ time≤ 3000000*((Encoding.vista.encode vista).length+1)^5,
      Executes complete (inputStore 50 (Encoding.vista.encode vista)) time
        (outputStore 50 (outputWord vista)) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista valid
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ 54000*((Encoding.vista.encode vista).length+1)^5 ∧
      HaltsAt completeRaw.program (Encoding.vista.encode vista) time last ∧ last.store 1=outputWord vista :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  obtain ⟨time,bounded,run⟩:=isolate_halts completeRaw (Encoding.vista.encode vista) (outputWord vista) _ rawHalt
  have linear:(Encoding.vista.encode vista).length+1≤ ((Encoding.vista.encode vista).length+1)^5:=
    Nat.le_self_pow (by decide) _
  exact ⟨time,bounded.trans (by omega),run⟩
end Counting.StackMachine.ProtocolVista
end
section
namespace Counting.StackMachine.NetworkComplement
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
def initialData (input witness : List Bool) (accepted : Bool) : Fin 30→List Bool :=
  fun r=>if r=0 then input else if r=1 then witness else if r=2 then [accepted] else []
def prepare : Routine 158 := sequence (ofProgram (flaggedProgram 156 0 130 1 132))
  (sequence (ofProgram (ListPrograms.copyProgram 157 0 131 1)) (clear 0))
theorem prepare_executes (input : List Bool) :
    ∃time≤9*input.length+9,
      Executes prepare (inputStore 158 input) time
        (file (initialData (unframePayload input) (unframeSuffix input) (Encoding.unframe input).isSome)) := by
  obtain ⟨t0,b0,r0⟩ := flagged_executes 156 (0:Fin 160) 130 1 132
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (inputStore 158 input) (by simp [inputStore])
  rw [flagged_result_updates 156 (0:Fin 160) 130 1 132
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (inputStore 158 input) (by simp [inputStore])] at r0
  simp only [inputStore,show (130:Fin 160)≠0 by decide,show (132:Fin 160)≠0 by decide,
    ↓reduceIte,List.append_nil] at r0
  let parsed := Function.update (Function.update (Function.update (inputStore 158 input)
    0 (unframeSuffix input)) 130 (unframePayload input)) 132 [(Encoding.unframe input).isSome]
  have copying := copy_executes 157 (0:Fin 160) 131 1 (by decide) (by decide) (by decide)
    parsed (by simp [parsed,inputStore])
  have p0 : parsed 0=unframeSuffix input := by simp [parsed]
  have p1 : parsed 131=[] := by simp [parsed,inputStore]
  rw [p0,p1,List.append_nil] at copying
  let copied := Function.update parsed 131 (unframeSuffix input)
  have clearing := clear_executes (0:Fin 160) copied
  rw [show copied 0=unframeSuffix input by simp [copied,p0]] at clearing
  have final : Function.update copied 0 []=
      file (initialData (unframePayload input) (unframeSuffix input) (Encoding.unframe input).isSome) := by
    funext r
    fin_cases r <;> simp [copied,parsed,file,initialData,inputStore]
  rw [final] at clearing
  have suffixBound := unframe_suffix_length input
  refine ⟨t0+1+(5*(unframeSuffix input).length+2+1+((unframeSuffix input).length+1)),?_,
    r0.sequence (copying.sequence clearing)⟩
  change t0≤3*input.length+4 at b0
  omega
def copyExternal (source target : Fin 30) : Routine 158 :=
  ofProgram (ListPrograms.copyProgram 157 (context source) (context target) 0)
theorem copyExternal_executes (data : Fin 30→List Bool) (source target : Fin 30) (different : source≠target) :
    Executes (copyExternal source target) (file data) (5*(data source).length+2)
      (file (Function.update data target (data source++data target))) := by
  have run := copy_executes 157 (context source) (context target) 0
    (fun h=>different (context.injective h)) (context_ne_local source 0 (by decide))
    (context_ne_local target 0 (by decide)) (file data) (by simp)
  simpa only [copyExternal,file_context,file_update] using run
def assemble : Routine 158 := sequence (copyExternal 1 6)
  (sequence (copyExternal 5 6) (copyExternal 4 6))
theorem assemble_executes (data : Fin 30→List Bool) (empty : data 6=[]) :
    Executes assemble (file data) (5*((data 1).length+(data 5).length+(data 4).length)+8)
      (file (Function.update data 6 (data 4++data 5++data 1))) := by
  have r0 := copyExternal_executes data 1 6 (by decide)
  rw [empty,List.append_nil] at r0
  let d1 := Function.update data 6 (data 1)
  have r1 := copyExternal_executes d1 5 6 (by decide)
  have d15 : d1 5=data 5 := by simp [d1]
  have d16 : d1 6=data 1 := by simp [d1]
  rw [d15,d16] at r1
  let d2 := Function.update d1 6 (data 5++data 1)
  have r2 := copyExternal_executes d2 4 6 (by decide)
  have d24 : d2 4=data 4 := by simp [d2,d1]
  have d26 : d2 6=data 5++data 1 := by simp [d2]
  rw [d24,d26] at r2
  have final : Function.update d2 6 (data 4++(data 5++data 1))=
      Function.update data 6 (data 4++data 5++data 1) := by
    simp only [d2,d1,Function.update_idem,List.append_assoc]
  rw [final] at r2
  have composed := r0.sequence (r1.sequence r2)
  simpa only [assemble,show 5*(data 1).length+2+1+(5*(data 5).length+2+1+(5*(data 4).length+2))=
    5*((data 1).length+(data 5).length+(data 4).length)+8 by omega] using composed
end Counting.StackMachine.NetworkComplement
end
section
namespace Counting.StackMachine.ProtocolBottom
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
abbrev prepareTable : Routine 50 := ProtocolVista.prepareTable
def prepared (vista : Executable.Vista) : Store 50 :=
  Function.update (ProtocolVista.file vista (vista.node vista.bottom).level.bits [] []) 44 [(vista.node vista.bottom).leader]
def outputWord (vista : Executable.Vista) : List Bool :=
  Encoding.natural.encode (vista.node vista.bottom).level++[(vista.node vista.bottom).leader]
theorem readBottom_file (vista : Executable.Vista) (valid : vista.valid=true) :
    ∃ time≤ 10000*((Encoding.vista.encode vista).length+1)^4,
      Executes readBottom (ProtocolVista.file vista [] [] []) time (prepared vista) := by
  obtain ⟨time,bounded,run⟩:=readBottom_executes (ProtocolVista.file vista [] [] []) vista valid true [] rfl
    (by intro r small different;fin_cases r <;> simp_all [ProtocolVista.file]) rfl rfl rfl rfl rfl
    (Encoding.natural.encode vista.bottom) rfl rfl
  have target:Function.update (ProtocolVista.file vista [] [] []) 42 (vista.node vista.bottom).level.bits=
      ProtocolVista.file vista (vista.node vista.bottom).level.bits [] [] := by
    funext r;fin_cases r <;> simp [ProtocolVista.file]
  rw [target] at run
  exact ⟨time,bounded.trans (Nat.mul_le_mul_left 10000
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ProtocolVista.tableWord_length vista) 1) 4)),run⟩
abbrev finish : Routine 50 := sequence (clear 1)
  (sequence (move 49 44 1 51) (frameRoutine 49 42 1 51))
theorem finish_executes (vista : Executable.Vista) :
    ∃ output,Executes finish (prepared vista) (5*(vista.node vista.bottom).level.size+18) output ∧
      output 1=outputWord vista := by
  have a:=clear_executes (1:Fin 52) (prepared vista)
  change Executes _ _ 2 (Function.update (prepared vista) 1 []) at a
  let erased:=Function.update (prepared vista) 1 []
  have b:=move_executes 49 (44:Fin 52) 1 51 (by decide) (by decide) (by decide) erased
    (by simp [erased,prepared,ProtocolVista.file])
  have source:erased 44=[(vista.node vista.bottom).leader] := by simp [erased,prepared]
  have vacant:erased 1=[] := by simp [erased]
  rw [source,vacant,List.append_nil,List.length_singleton] at b
  let moved:=Function.update (Function.update erased 1 [(vista.node vista.bottom).leader]) 44 []
  have c:=frame_executes_updates 49 (42:Fin 52) 1 51 (by decide) (by decide) (by decide) moved
    (by simp [moved,erased,prepared,ProtocolVista.file])
  have depth:moved 42=(vista.node vista.bottom).level.bits := by simp [moved,erased,prepared,ProtocolVista.file]
  have leader:moved 1=[(vista.node vista.bottom).leader] := by simp [moved]
  rw [depth,leader] at c
  have run:=a.sequence (b.sequence c)
  rw [Encoding.bits_length] at run
  refine ⟨Function.update (Function.update moved 42 []) 1
    (Encoding.frame (vista.node vista.bottom).level.bits++[(vista.node vista.bottom).leader]),?_,?_⟩
  · convert run using 1
    omega
  · simp [outputWord,Encoding.natural]
abbrev completeRaw : Routine 50 := sequence prepareTable (sequence readBottom finish)
theorem completeRaw_executes (vista : Executable.Vista) (valid : vista.valid=true) :
    ∃ time output,time≤ 13000*((Encoding.vista.encode vista).length+1)^4 ∧
      Executes completeRaw (inputStore 50 (Encoding.vista.encode vista)) time output ∧ output 1=outputWord vista := by
  obtain ⟨a,abound,arun⟩:=ProtocolVista.prepareTable_executes vista
  obtain ⟨b,bbound,brun⟩:=readBottom_file vista valid
  obtain ⟨output,crun,result⟩:=finish_executes vista
  have nodeBound:=Encoding.nodeBits_le_vista vista vista.bottom (RealizabilityVerifier.bottom_inside vista valid)
  have depthBound:(vista.node vista.bottom).level.size≤ (Encoding.vista.encode vista).length := by
    unfold Encoding.nodeBits at nodeBound
    omega
  let size:=(Encoding.vista.encode vista).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have linear:size≤ size^4:=Nat.le_self_pow (by decide) _
  have raised:a≤ 2100*size^4:=abound.trans
    (Nat.mul_le_mul_left 2100 (Nat.pow_le_pow_right positive (by decide)))
  refine ⟨_,output,?_,arun.sequence (brun.sequence crun),result⟩
  change a+1+(b+1+(5*(vista.node vista.bottom).level.size+18))≤ 13000*size^4
  dsimp only [size] at linear raised ⊢
  omega
abbrev complete : Routine 50 := isolate completeRaw
theorem complete_executes (vista : Executable.Vista) (valid : vista.valid=true) :
    ∃ time≤ 1000000*((Encoding.vista.encode vista).length+1)^4,
      Executes complete (inputStore 50 (Encoding.vista.encode vista)) time
        (outputStore 50 (outputWord vista)) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista valid
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ 13000*((Encoding.vista.encode vista).length+1)^4 ∧
      HaltsAt completeRaw.program (Encoding.vista.encode vista) time last ∧ last.store 1=outputWord vista :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  obtain ⟨time,bounded,run⟩:=isolate_halts completeRaw (Encoding.vista.encode vista) (outputWord vista) _ rawHalt
  have linear:(Encoding.vista.encode vista).length+1≤ ((Encoding.vista.encode vista).length+1)^4:=
    Nat.le_self_pow (by decide) _
  exact ⟨time,bounded.trans (by omega),run⟩
end Counting.StackMachine.ProtocolBottom
end
section
namespace Counting.StackMachine.DagUpdate.NodeMap
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def parentNumber (node : Executable.Node) : Nat := (node.parent.map (·+1)).getD 0
def readLabels : Routine 62 :=
  sequence (ofProgram (unframeProgram 61 0 40 44))
    (sequence (ofProgram (unframeProgram 61 0 41 44))
      (sequence (readBit 0 42) (ofProgram (unframeProgram 61 0 43 44))))
def labelsResult (store : Store 62) (node : Executable.Node) (suffix : List Bool) : Store 62 :=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    0 ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix))
    40 node.level.bits) 41 (parentNumber node).bits) 42 [node.leader]) 43 node.degree.bits
theorem readLabels_executes (store : Store 62) (node : Executable.Node) (suffix : List Bool)
    (input : store 0=Encoding.node.encode node++suffix)
    (empty : ∀ r : Fin 64,40 ≤ r.val → r.val ≤ 44 → store r=[]) :
    Executes readLabels store
      (5*(node.level.bits.length+(parentNumber node).bits.length+node.degree.bits.length)+11)
      (labelsResult store node suffix) := by
  let incoming:=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix
  let afterParent:=node.leader::(Encoding.frame node.degree.bits++incoming)
  let afterLevel:=Encoding.frame (parentNumber node).bits++afterParent
  have first:=unframe_canonical_executes 61 (0:Fin 64) 40 44 (by decide) (by decide) (by decide)
    store node.level.bits afterLevel (by
      simpa [Encoding.node,Encoding.transport,Encoding.nodeFields,Encoding.product,Encoding.natural,
        Encoding.optionalNatural,Encoding.boolean,parentNumber,afterLevel,afterParent,incoming,List.append_assoc] using input)
    (empty 44 (by decide) (by decide))
  rw [empty 40 (by decide) (by decide),List.append_nil] at first
  let levelRead:=Function.update (Function.update store 0 afterLevel) 40 node.level.bits
  have second:=unframe_canonical_executes 61 (0:Fin 64) 41 44 (by decide) (by decide) (by decide)
    levelRead (parentNumber node).bits afterParent (by simp [levelRead,afterLevel]) (by simp [levelRead,empty])
  have parentEmpty : levelRead 41=[] := by simp [levelRead,empty]
  rw [parentEmpty,List.append_nil] at second
  let parentRead:=Function.update (Function.update levelRead 0 afterParent) 41 (parentNumber node).bits
  have leader:=readBit_executes (0:Fin 64) 42 (by decide) parentRead node.leader
    (Encoding.frame node.degree.bits++incoming) (by simp [parentRead,afterParent])
  have leaderEmpty : parentRead 42=[] := by simp [parentRead,levelRead,empty]
  rw [leaderEmpty] at leader
  let leaderRead:=Function.update (Function.update parentRead 0 (Encoding.frame node.degree.bits++incoming)) 42 [node.leader]
  have last:=unframe_canonical_executes 61 (0:Fin 64) 43 44 (by decide) (by decide) (by decide)
    leaderRead node.degree.bits incoming (by simp [leaderRead]) (by simp [leaderRead,parentRead,levelRead,empty])
  have degreeEmpty : leaderRead 43=[] := by simp [leaderRead,parentRead,levelRead,empty]
  rw [degreeEmpty,List.append_nil] at last
  have final : Function.update (Function.update leaderRead 0 incoming) 43 node.degree.bits=labelsResult store node suffix := by
    funext r
    by_cases r0 : r=0
    · subst r;simp [labelsResult,incoming]
    · by_cases r40 : r=40 <;> by_cases r41 : r=41 <;> by_cases r42 : r=42 <;> by_cases r43 : r=43 <;>
        simp [labelsResult,leaderRead,parentRead,levelRead,r0,r40,r41,r42,r43]
  rw [final] at last
  have ran:=first.sequence (second.sequence (leader.sequence last))
  convert ran using 1 <;> first | rfl | omega
end Counting.StackMachine.DagUpdate.NodeMap
end
section
namespace Counting.StackMachine.DagUpdate.NodeMap
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def levelEmitter : BinaryEmitterWorkspace 60 := ⟨![40,46,47,48],by decide⟩
def parentEmitter : BinaryEmitterWorkspace 60 := ⟨![45,46,47,48],by decide⟩
def degreeEmitter : BinaryEmitterWorkspace 60 := ⟨![43,46,47,48],by decide⟩
def assemble : Routine 62 := sequence (emitBinary 60 levelEmitter)
  (sequence (emitBinary 60 parentEmitter)
    (sequence (readBit 42 46) (sequence (emitBinary 60 degreeEmitter)
      (sequence (ofProgram (ListPrograms.reverseProgram 62 2 46))
        (sequence (ofProgram (ListPrograms.reverseProgram 62 46 3)) (clear 41))))))
def assembledResult (store : Store 62) (node : Executable.Node) : Store 62 :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update store 2 []) 40 []) 41 []) 42 []) 43 []) 45 []) 3 (Encoding.node.encode node)
theorem assemble_executes (store : Store 62) (node : Executable.Node)
    (levelAt : store 40=node.level.bits) (parentAt : store 45=(parentNumber node).bits)
    (leaderAt : store 42=[node.leader]) (degreeAt : store 43=node.degree.bits)
    (incomingAt : store 2=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming)
    (outputEmpty : store 3=[]) (e46 : store 46=[]) (e47 : store 47=[]) (e48 : store 48=[]) :
    Executes assemble store
      (9*(node.level.bits.length+(parentNumber node).bits.length+node.degree.bits.length)+
        2*((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming).length+
        2*(Encoding.node.encode node).length+(store 41).length+35)
      (assembledResult store node) := by
  have first:=emitBinary_executes 60 levelEmitter store e47 e48
  have lv : store (levelEmitter 0)=node.level.bits := levelAt
  have le : store (levelEmitter 1)=[] := e46
  rw [lv,le,List.append_nil] at first
  let level:=Function.update (Function.update store 40 []) 46 (Encoding.frame node.level.bits).reverse
  have second:=emitBinary_executes 60 parentEmitter level (by simp [parentEmitter,level,e47]) (by simp [parentEmitter,level,e48])
  have pv : level (parentEmitter 0)=(parentNumber node).bits := by simp [level,parentEmitter,parentAt]
  have pl : level (parentEmitter 1)=(Encoding.frame node.level.bits).reverse := by simp [level,parentEmitter]
  rw [pv,pl] at second
  let parent:=Function.update (Function.update level 45 []) 46
    ((Encoding.frame (parentNumber node).bits).reverse++(Encoding.frame node.level.bits).reverse)
  have leader:=readBit_executes (42:Fin 64) 46 (by decide) parent node.leader []
    (by simp [parent,level,leaderAt])
  let led:=Function.update (Function.update parent 42 []) 46 (node.leader::parent 46)
  have fourth:=emitBinary_executes 60 degreeEmitter led
    (by simp [degreeEmitter,led,parent,level,e47]) (by simp [degreeEmitter,led,parent,level,e48])
  have dv : led (degreeEmitter 0)=node.degree.bits := by simp [degreeEmitter,led,parent,level,degreeAt]
  rw [dv] at fourth
  let degree:=Function.update (Function.update led 43 []) 46
    ((Encoding.frame node.degree.bits).reverse++led 46)
  have incoming:=reverse_executes 62 (2:Fin 64) 46 (by decide) degree
  have inputAt : degree 2=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming := by
    simp [degree,led,parent,level,incomingAt]
  rw [inputAt] at incoming
  let reversed:=Function.update (Function.update degree 2 []) 46
    (((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming).reverse++degree 46)
  have fullAt : reversed 46=(Encoding.node.encode node).reverse := by
    simp [reversed,degree,led,parent,Encoding.node,Encoding.transport,Encoding.nodeFields,Encoding.product,
      Encoding.natural,Encoding.optionalNatural,Encoding.boolean,parentNumber,List.reverse_append,List.append_assoc]
  have finish:=reverse_executes 62 (46:Fin 64) 3 (by decide) reversed
  have outAt : reversed 3=[] := by simp [reversed,degree,led,parent,level,outputEmpty]
  rw [fullAt,outAt,List.reverse_reverse,List.append_nil,List.length_reverse] at finish
  let forward:=Function.update (Function.update reversed 46 []) 3 (Encoding.node.encode node)
  have clearing:=clear_executes (41:Fin 64) forward
  have oldAt : forward 41=store 41 := by simp [forward,reversed,degree,led,parent,level]
  rw [oldAt] at clearing
  have final : Function.update forward 41 []=assembledResult store node := by
    funext r
    fin_cases r <;> simp [forward,reversed,degree,led,parent,level,assembledResult,e46]
  rw [final] at clearing
  have ran:=first.sequence (second.sequence (leader.sequence (fourth.sequence (incoming.sequence (finish.sequence clearing)))))
  convert ran using 1 <;> first | rfl | omega
end Counting.StackMachine.DagUpdate.NodeMap
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def parserRoles : Fin 17 ↪ Fin 32 := ⟨fun r=>⟨r.val,by have:=r.isLt;omega⟩,by
  intro a b equal
  apply Fin.ext
  exact congrArg (fun r : Fin 32=>r.val) equal⟩
def nodeParser : VerifiedParser 30 0 1 2 Executable.Node Encoding.node :=
  DagParser.node.relabel parserRoles
def equalityRoles : Fin 6 ↪ Fin 32 := ⟨![17,2,20,21,22,23],by decide⟩
def step : Routine 30 := sequence nodeParser.routine
  (sequence (Compare.preservingEquality 26 equalityRoles)
    (sequence selectMatch (clear 2)))
def stepped (store : Store 30) (query node : Executable.Node) (found : Bool)
    (suffix : List Bool) : Store 30 :=
  Function.update (Function.update (Function.update store 0 suffix) 19 [found || decide (query=node)]) 18
    (if found || decide (query=node) then store 18 else true::store 18)
theorem step_executes (store : Store 30) (query node : Executable.Node) (found : Bool)
    (suffix : List Bool)
    (source : store 0=Encoding.node.encode node++suffix)
    (queryAt : store 17=(Encoding.node.encode query).reverse)
    (status : store 1=[true]) (foundAt : store 19=[found])
    (empty : ∀ r : Fin 32,(2 ≤ r.val ∧ r.val ≤ 16) ∨ (20 ≤ r.val ∧ r.val ≤ 23) → store r=[]) :
    ∃ time ≤ 3000*((store 0).length+(store 17).length+1)^3,
      Executes step store time (stepped store query node found suffix) := by
  have work (r : Fin 32) (member : r∈nodeParser.work) : store r=[] := by
    change r∈DagParser.node.work.map parserRoles at member
    obtain ⟨small,inside,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨n0,n1,_⟩ := DagParser.node.separate small inside
    apply empty
    left
    dsimp only [parserRoles,Function.Embedding.coeFn_mk]
    have := small.isLt
    have zero : small.val≠0 := by intro eq;apply n0;exact Fin.ext eq
    have one : small.val≠1 := by intro eq;apply n1;exact Fin.ext eq
    omega
  obtain ⟨readTime,readBound,reading⟩ := nodeParser.executes store true [] status work
  rw [source,nodeParser.roundtrip] at reading
  let read := Function.update (Function.update store 0 suffix) 2 (Encoding.node.encode node).reverse
  have readAs : parseStore 0 1 2 store true [] ⟨suffix,Encoding.node.encode node,true⟩=read := by
    funext r
    by_cases r0 : r=0 <;> by_cases r1 : r=1 <;> by_cases r2 : r=2 <;>
      simp_all [parseStore,read]
  rw [readAs] at reading
  have compared := Compare.preservingEquality_executes 26 equalityRoles read
    (by simp [read,equalityRoles,empty]) (by simp [read,equalityRoles,empty])
    (by simp [read,equalityRoles,empty])
  have queryRead : read (equalityRoles 0)=(Encoding.node.encode query).reverse := by
    simp [read,equalityRoles,queryAt]
  have nodeRead : read (equalityRoles 1)=(Encoding.node.encode node).reverse := by
    simp [read,equalityRoles]
  have outputRead : read (equalityRoles 2)=[] := by simp [read,equalityRoles,empty]
  rw [queryRead,nodeRead,outputRead] at compared
  have equal : decide ((Encoding.node.encode query).reverse=(Encoding.node.encode node).reverse)=
      decide (query=node) := by simp [Encoding.node.injective.eq_iff]
  rw [equal] at compared
  let checked := Function.update read 20 [decide (query=node)]
  obtain ⟨selectTime,selectBound,selectedRun⟩ := selectMatch_executes checked found (decide (query=node))
    (by simp [checked,read,foundAt]) (by simp [checked])
  let picked := selected checked found (decide (query=node))
  have cleared := clear_executes (2:Fin 32) picked
  have pickedCode : picked 2=(Encoding.node.encode node).reverse := by
    simp [picked,selected,checked,read]
  rw [pickedCode,List.length_reverse] at cleared
  have final : Function.update picked 2 []=stepped store query node found suffix := by
    funext r
    fin_cases r <;> simp [picked,selected,checked,read,stepped,empty]
  rw [final] at cleared
  refine ⟨_,?_,reading.sequence (compared.sequence (selectedRun.sequence cleared))⟩
  have compareBound := Compare.preservingCost_le (Encoding.node.encode query).reverse
    (Encoding.node.encode node).reverse
  simp only [List.length_reverse] at compareBound
  change readTime ≤ 2029*((store 0).length+1)^3 at readBound
  have nodeSize : (Encoding.node.encode node).length ≤ (store 0).length := by
    rw [source,List.length_append]
    omega
  have querySize : (Encoding.node.encode query).length=(store 17).length := by
    rw [queryAt,List.length_reverse]
  let K := (store 0).length+(store 17).length+1
  have positive : 1 ≤ K := by omega
  have fieldsBound : (Encoding.node.encode node).length+(Encoding.node.encode query).length ≤ K := by omega
  have cube : K ≤ K^3 := Nat.le_self_pow (by decide) _
  have parserPower := Nat.pow_le_pow_left (show (store 0).length+1 ≤ K by omega) 3
  have one : 1 ≤ K^3 := one_le_pow₀ positive
  change _ ≤ 3000*K^3
  nlinarith only [readBound,parserPower,compareBound,selectBound,fieldsBound,positive,cube,one]
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def scanState (query : Executable.Node) : List Executable.Node → Bool → Nat → Bool×Nat
  | [],found,index => (found,index)
  | node::rest,found,index =>
      let next := found || decide (query=node)
      scanState query rest next (if next then index else index+1)
abbrev loop : Routine 30 := forEach 24 step
def scanned (store : Store 30) (query : Executable.Node) (nodes : List Executable.Node)
    (found : Bool) (index : Nat) (suffix : List Bool) : Store 30 :=
  let result := scanState query nodes found index
  Function.update (Function.update (Function.update (Function.update store 0 suffix) 24 [])
    19 [result.1]) 18 (List.replicate result.2 true)
theorem loop_executes (store : Store 30) (query : Executable.Node)
    (nodes : List Executable.Node) (found : Bool) (index : Nat) (suffix : List Bool) (L : Nat)
    (source : store 0=Encoding.sequence Encoding.node nodes++suffix)
    (queryAt : store 17=(Encoding.node.encode query).reverse)
    (status : store 1=[true]) (foundAt : store 19=[found])
    (indexAt : store 18=List.replicate index true)
    (counter : store 24=List.replicate nodes.length true)
    (empty : ∀ r : Fin 32,(2 ≤ r.val ∧ r.val ≤ 16) ∨ (20 ≤ r.val ∧ r.val ≤ 23) → store r=[])
    (sourceLimit : (store 0).length ≤ L) :
    ∃ time ≤ nodes.length*(3000*(L+(Encoding.node.encode query).length+1)^3+2)+1,
      Executes loop store time (scanned store query nodes found index suffix) := by
  induction nodes generalizing store found index with
  | nil =>
    have counterEmpty : store 24=[] := by simpa using counter
    have sourceAt : store 0=suffix := by simpa [Encoding.sequence] using source
    obtain ⟨ran,halted⟩ := repeat_empty (24:Fin 32) step store counterEmpty
    have final : scanned store query [] found index suffix=store := by
      funext r
      by_cases r0 : r=0 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;> by_cases r24 : r=24 <;>
        simp [scanned,scanState,r0,r18,r19,r24,sourceAt,counterEmpty,indexAt,foundAt]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons node nodes ih =>
    let consumed := Function.update store 24 (List.replicate nodes.length true)
    have consumedEmpty (r : Fin 32) (member : (2 ≤ r.val ∧ r.val ≤ 16) ∨ (20 ≤ r.val ∧ r.val ≤ 23)) : consumed r=[] := by
      have ne : r≠24 := by intro equal;subst r;norm_num at member
      simp [consumed,ne,empty r member]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ := step_executes consumed query node found
      (Encoding.sequence Encoding.node nodes++suffix)
      (by simpa [consumed,Encoding.sequence,List.append_assoc] using source)
      (by simp [consumed,queryAt]) (by simp [consumed,status]) (by simp [consumed,foundAt]) consumedEmpty
    let next := found || decide (query=node)
    let nextIndex := if next then index else index+1
    let middle := stepped consumed query node found (Encoding.sequence Encoding.node nodes++suffix)
    have middleEmpty (r : Fin 32) (member : (2 ≤ r.val ∧ r.val ≤ 16) ∨ (20 ≤ r.val ∧ r.val ≤ 23)) : middle r=[] := by
      have n0 : r≠0 := by intro equal;subst r;norm_num at member
      have n18 : r≠18 := by intro equal;subst r;norm_num at member
      have n19 : r≠19 := by intro equal;subst r;norm_num at member
      simp [middle,stepped,n0,n18,n19,consumedEmpty r member]
    have middleIndex : middle 18=List.replicate nextIndex true := by
      change (if next then consumed 18 else true::consumed 18)=
        List.replicate (if next then index else index+1) true
      have current : consumed 18=List.replicate index true := by simp [consumed,indexAt]
      rw [current]
      cases next <;> simp [List.replicate_succ]
    have tailSize : (middle 0).length ≤ L := by
      have inputLength : (store 0).length=(Encoding.node.encode node).length+
          (Encoding.sequence Encoding.node nodes++suffix).length := by
        rw [source]
        simp [Encoding.sequence,List.length_append]
      simp only [middle,stepped,Function.update_of_ne (show (0:Fin 32)≠18 by decide),
        Function.update_of_ne (show (0:Fin 32)≠19 by decide),Function.update_self]
      omega
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih middle next nextIndex
      (by simp [middle,stepped]) (by simp [middle,stepped,consumed,queryAt])
      (by simp [middle,stepped,consumed,status]) (by simp [middle,stepped,next])
      middleIndex (by simp [middle,stepped,consumed]) middleEmpty tailSize
    have firstRun := repeat_iteration (24:Fin 32) step store true (List.replicate nodes.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter) bodyTime bodyFinish bodyRun bodyHalt
    have final : scanned middle query nodes next nextIndex suffix=
        scanned store query (node::nodes) found index suffix := by
      funext r
      by_cases r0 : r=0 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;> by_cases r24 : r=24 <;>
        simp [scanned,scanState,middle,stepped,consumed,next,nextIndex,r0,r18,r19,r24]
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · have inputSame : consumed 0=store 0 := by simp [consumed]
      have querySame : (consumed 17).length=(Encoding.node.encode query).length := by
        simp [consumed,queryAt]
      rw [inputSame,querySame] at bodyBound
      have bounded : bodyTime ≤ 3000*(L+(Encoding.node.encode query).length+1)^3 :=
        bodyBound.trans (Nat.mul_le_mul_left 3000 (Nat.pow_le_pow_left (by omega) 3))
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Intern
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Intern
theorem scanState_found (query : Executable.Node) (nodes : List Executable.Node) (index : Nat) :
    scanState query nodes true index=(true,index) := by
  induction nodes with
  | nil => rfl
  | cons node nodes ih => simpa [scanState] using ih
theorem scanState_firstIndex (query : Executable.Node) (nodes : List Executable.Node) (index : Nat) :
    scanState query nodes false index=
      ((Executable.firstIndex query nodes).isSome,
        index+(Executable.firstIndex query nodes).getD nodes.length) := by
  induction nodes generalizing index with
  | nil => simp [scanState,Executable.firstIndex]
  | cons node nodes ih =>
    by_cases equal : node=query
    · subst node
      simp [scanState,Executable.firstIndex,scanState_found]
    · have reverse : query≠node := Ne.symm equal
      simp only [scanState,reverse,decide_false,Bool.false_or,Bool.false_eq_true,ite_false]
      rw [ih]
      simp only [Executable.firstIndex,beq_iff_eq,equal,ite_false]
      cases value : Executable.firstIndex query nodes <;> simp [Nat.add_comm,Nat.add_left_comm]
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def headerRoles : FullListWorkspace 15 :=
  ⟨![0,1,2,3,24,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def readHeader : Routine 30 := readListHeader 15 headerRoles
theorem readHeader_executes (store : Store 30) (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 0=(Encoding.list Encoding.node).encode nodes++suffix)
    (status : store 1=[true])
    (empty : ∀ r : Fin 32,(2 ≤ r.val ∧ r.val ≤ 16) ∨ r=24 → store r=[]) :
    ∃ time ≤ 1820*((store 0).length+1)^3,
      Executes readHeader store time
        (Function.update (Function.update store 0 (Encoding.sequence Encoding.node nodes++suffix))
          24 (List.replicate nodes.length true)) := by
  apply readListHeader_canonical 15 headerRoles store true [] status _ Encoding.node _ nodes suffix source
  · intro r member
    fin_cases r <;> simp_all [headerRoles]
  · intro value
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def scan : Routine 30 := sequence readHeader loop
def searchResult (store : Store 30) (query : Executable.Node) (nodes : List Executable.Node)
    (suffix : List Bool) : Store 30 :=
  let result := Executable.firstIndex query nodes
  Function.update (Function.update (Function.update store 0 suffix) 19 [result.isSome]) 18
    (List.replicate (result.getD nodes.length) true)
theorem scan_executes (store : Store 30) (query : Executable.Node)
    (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 0=(Encoding.list Encoding.node).encode nodes++suffix)
    (queryAt : store 17=(Encoding.node.encode query).reverse)
    (status : store 1=[true]) (foundAt : store 19=[false]) (indexAt : store 18=[])
    (empty : ∀ r : Fin 32,(2 ≤ r.val ∧ r.val ≤ 16) ∨ (20 ≤ r.val ∧ r.val ≤ 24) → store r=[]) :
    ∃ time ≤ 5000*((store 0).length+(store 17).length+1)^4,
      Executes scan store time (searchResult store query nodes suffix) := by
  obtain ⟨headerTime,headerBound,headerRun⟩ := readHeader_executes store nodes suffix source status (by
    intro r member
    apply empty
    rcases member with first|last
    · exact Or.inl first
    · subst r;right;decide)
  let ready := Function.update (Function.update store 0 (Encoding.sequence Encoding.node nodes++suffix)) 24
    (List.replicate nodes.length true)
  have tailBound : (ready 0).length ≤ (store 0).length := by
    simp only [ready,Function.update_of_ne (show (0:Fin 32)≠24 by decide),Function.update_self]
    rw [source]
    simp only [Encoding.list,List.length_append]
    omega
  have work (r : Fin 32) (member : (2 ≤ r.val ∧ r.val ≤ 16) ∨ (20 ≤ r.val ∧ r.val ≤ 23)) : ready r=[] := by
    have n0 : r≠0 := by intro equal;subst r;norm_num at member
    have n24 : r≠24 := by intro equal;subst r;norm_num at member
    have original : store r=[] := empty r (by omega)
    simp [ready,n0,n24,original]
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes ready query nodes false 0 suffix (store 0).length
    (by simp [ready]) (by simp [ready,queryAt]) (by simp [ready,status])
    (by simp [ready,foundAt]) (by simp [ready,indexAt]) (by simp [ready]) work tailBound
  have final : scanned ready query nodes false 0 suffix=searchResult store query nodes suffix := by
    funext r
    rw [scanned,scanState_firstIndex]
    by_cases r0 : r=0 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;> by_cases r24 : r=24 <;>
      simp [ready,searchResult,r0,r18,r19,r24,empty]
  rw [final] at loopRun
  refine ⟨headerTime+1+loopTime,?_,headerRun.sequence loopRun⟩
  have nodesBound : nodes.length ≤ (store 0).length := by
    have count := DagValidation.node_sequence_count_le nodes
    rw [source]
    simp only [Encoding.list,List.length_append]
    omega
  have queryLength : (store 17).length=(Encoding.node.encode query).length := by
    rw [queryAt,List.length_reverse]
  rw [←queryLength] at loopBound
  let K := (store 0).length+(store 17).length+1
  have positive : 1 ≤ K := by omega
  have nodesK : nodes.length ≤ K := by omega
  have loopK := (Nat.mul_le_mul_right (3000*K^3+2) nodesK)
  have headerK := Nat.pow_le_pow_left (show (store 0).length+1 ≤ K by omega) 3
  have k1 : K ≤ K^4 := Nat.le_self_pow (by decide) _
  have k3 : K^3 ≤ K^4 := pow_le_pow_right₀ positive (by decide)
  have one : 1 ≤ K^4 := one_le_pow₀ positive
  change _ ≤ 5000*K^4
  change loopTime ≤ nodes.length*(3000*K^3+2)+1 at loopBound
  have power : K*K^3=K^4 := by ring
  nlinarith only [headerBound,loopBound,loopK,headerK,k1,k3,one,power]
end Counting.StackMachine.DagUpdate.Intern
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Canonical
open Executable
def commitRecord (state : CanonicalState) (record : Sort.Record) : CanonicalState :=
  let next:=intern state.1 record.2
  (next.1,state.2.set! record.1 next.2)
theorem canonicalInsert_frozen (source : Vista) (mapping : Array Nat) (indices : List Nat)
    (state : CanonicalState)
    (same : ∀ index∈indices,referenceMap state.2 (source.node index)=referenceMap mapping (source.node index))
    (independent : ∀ index∈indices,∀ other∈indices,
      (∀ parent,(source.node other).parent=some parent → index≠parent) ∧
      ∀ edge∈(source.node other).incoming,index≠edge.1) :
    indices.foldl (canonicalInsert source) state=
      (Sort.indexedSignatures source mapping indices).foldl commitRecord state := by
  induction indices generalizing state with
  | nil=>rfl
  | cons index rest ih=>
    have step:canonicalInsert source state index=
        commitRecord state (index,referenceMap mapping (source.node index)):=by
      unfold canonicalInsert commitRecord
      rw [same index (by simp)]
    simp only [List.foldl_cons,Sort.indexedSignatures,List.map_cons]
    rw [←step]
    apply ih
    · intro other member
      have unrelated:=independent index (by simp) other (by simp [member])
      change referenceMap (state.2.set! index
        (intern state.1 (referenceMap state.2 (source.node index))).2) (source.node other)=_
      rw [referenceMap_set_ne _ _ _ _ unrelated.1 unrelated.2]
      exact same other (by simp [member])
    · intro first memFirst other memOther
      exact independent first (by simp [memFirst]) other (by simp [memOther])
theorem nodesValid_references_lower (source : Vista) (valid : NodesValid source) (index : Nat)
    (inside : index<source.nodes.size) :
    ReferencesIn (source.node index) (lowerNodes source (source.node index).level) := by
  obtain zero | positive:=nodeReady_of_check source index inside (valid index inside)
  · constructor
    · intro parent parentAt
      rw [zero.2.1] at parentAt
      contradiction
    · intro edge member
      rw [zero.2.2.2] at member
      contradiction
  · obtain ⟨_,parent,parentAt,parentInside,parentLevel,_,_,incoming⟩:=positive
    constructor
    · intro p same
      have equal:parent=p:=Option.some.inj (parentAt.symm.trans same)
      subst p
      exact (mem_lowerNodes _ _ _).mpr ⟨parentInside,by omega⟩
    · intro edge member
      obtain ⟨edgeInside,edgeLevel⟩:=incoming edge member
      exact (mem_lowerNodes _ _ _).mpr ⟨edgeInside,by omega⟩
theorem canonicalLevel_records (source : Vista) (valid : NodesValid source)
    (state : CanonicalState) (level : Nat) :
    canonicalLevel source state level=
      ((Sort.indexedSignatures source state.2 (levelNodes source level)).insertionSort
        (fun a b=>Sort.recordLE a b=true)).foldl commitRecord state := by
  rw [Sort.indexedSignatures_sorted]
  apply canonicalInsert_frozen
  · intro index member
    rfl
  · intro index member other otherMember
    have indexLevel:index<source.nodes.size ∧ (source.node index).level=level:=by
      simpa only [List.mem_mergeSort,levelNodes,List.mem_filter,List.mem_range,beq_iff_eq] using member
    have otherLevel:other<source.nodes.size ∧ (source.node other).level=level:=by
      simpa only [List.mem_mergeSort,levelNodes,List.mem_filter,List.mem_range,beq_iff_eq] using otherMember
    have references:=nodesValid_references_lower source valid other otherLevel.1
    constructor
    · intro parent parentAt equal
      have lower:=(mem_lowerNodes _ _ _).mp (references.1 parent parentAt)
      rw [←equal,indexLevel.2,otherLevel.2] at lower
      omega
    · intro edge edgeAt equal
      have lower:=(mem_lowerNodes _ _ _).mp (references.2 edge edgeAt)
      rw [←equal,indexLevel.2,otherLevel.2] at lower
      omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem sequence_key (node : Node) :
    Encoding.sequence Encoding.natural node.key=
      Encoding.natural.encode node.level++
      Encoding.natural.encode (if node.leader then 1 else 0)++
      Encoding.natural.encode ((node.parent.map (·+1)).getD 0)++
      Encoding.natural.encode node.degree++
      Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) node.incoming := by
  have edges (incoming : List (Nat×Nat)) :
      Encoding.sequence Encoding.natural (incoming.flatMap (fun edge=>[edge.1,edge.2]))=
        Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) incoming := by
    induction incoming with
    | nil => rfl
    | cons edge rest ih => simp [Encoding.sequence,Encoding.product,List.append_assoc,ih]
  simp only [Node.key,List.cons_append,List.nil_append,Encoding.sequence,edges]
  simp only [List.append_assoc]
end Counting.Executable
end
section
namespace Counting.StackMachine.DagUpdate.Key
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def encodeKey : Routine 62 := sequence NodeMap.readLabels
  (sequence (ofProgram (unframeProgram 61 0 44 49))
    (sequence (clear 44) (sequence (move 61 0 3 49)
      (sequence (frameRoutine 61 43 3 49) (sequence (frameRoutine 61 41 3 49)
        (sequence (emitLeader 42 3) (frameRoutine 61 40 3 49)))))))
def keyBudget (node : Executable.Node) : Nat :=
  10*(node.level.bits.length+(NodeMap.parentNumber node).bits.length+node.degree.bits.length)+
    6*node.incoming.length.bits.length+
    6*(Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) node.incoming).length+
    2*(Encoding.natural.encode (if node.leader then 1 else 0)).length+38
theorem encodeKey_executes (store : Store 62) (node : Executable.Node)
    (source : store 0=Encoding.node.encode node)
    (empty : ∀ r : Fin 64,r=3 ∨ (40 ≤ r.val ∧ r.val ≤ 44) ∨ r=49 → store r=[]) :
    Executes encodeKey store (keyBudget node)
      (Function.update (Function.update store 0 []) 3 (Encoding.sequence Encoding.natural node.key)) := by
  have labels := NodeMap.readLabels_executes store node [] (by simpa using source)
    (fun r lower upper=>empty r (Or.inr (Or.inl ⟨lower,upper⟩)))
  let stream := Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) node.incoming
  let read := NodeMap.labelsResult store node []
  have header := unframe_canonical_executes 61 (0:Fin 64) 44 49 (by decide) (by decide) (by decide)
    read node.incoming.length.bits stream (by
      simp [read,NodeMap.labelsResult,Encoding.list,Encoding.natural,stream])
    (by simp [read,NodeMap.labelsResult,empty])
  have headerEmpty : read 44=[] := by simp [read,NodeMap.labelsResult,empty]
  rw [headerEmpty,List.append_nil] at header
  let counted := Function.update (Function.update read 0 stream) 44 node.incoming.length.bits
  have erase := clear_executes (44:Fin 64) counted
  have countAt : counted 44=node.incoming.length.bits := by simp [counted]
  rw [countAt] at erase
  let stripped := Function.update counted 44 []
  have moveStream := move_executes 61 (0:Fin 64) 3 49 (by decide) (by decide) (by decide)
    stripped (by simp [stripped,counted,read,NodeMap.labelsResult,empty])
  have streamAt : stripped 0=stream := by simp [stripped,counted]
  have targetEmpty : stripped 3=[] := by simp [stripped,counted,read,NodeMap.labelsResult,empty]
  rw [streamAt,targetEmpty,List.append_nil] at moveStream
  let moved := Function.update (Function.update stripped 3 stream) 0 []
  have degree := frame_executes_updates 61 (43:Fin 64) 3 49 (by decide) (by decide) (by decide)
    moved (by simp [moved,stripped,counted,read,NodeMap.labelsResult,empty])
  have degreeAt : moved 43=node.degree.bits := by simp [moved,stripped,counted,read,NodeMap.labelsResult]
  have firstTarget : moved 3=stream := by simp [moved]
  rw [degreeAt,firstTarget] at degree
  let degreeRead := Function.update (Function.update moved 43 []) 3 (Encoding.frame node.degree.bits++stream)
  have parent := frame_executes_updates 61 (41:Fin 64) 3 49 (by decide) (by decide) (by decide)
    degreeRead (by simp [degreeRead,moved,stripped,counted,read,NodeMap.labelsResult,empty])
  have parentAt : degreeRead 41=(NodeMap.parentNumber node).bits := by
    simp [degreeRead,moved,stripped,counted,read,NodeMap.labelsResult]
  have secondTarget : degreeRead 3=Encoding.frame node.degree.bits++stream := by simp [degreeRead]
  rw [parentAt,secondTarget] at parent
  let parentRead := Function.update (Function.update degreeRead 41 []) 3
    (Encoding.frame (NodeMap.parentNumber node).bits++(Encoding.frame node.degree.bits++stream))
  have leader := emitLeader_executes (42:Fin 64) 3 (by decide) parentRead node.leader
    (by simp [parentRead,degreeRead,moved,stripped,counted,read,NodeMap.labelsResult])
  have thirdTarget : parentRead 3=Encoding.frame (NodeMap.parentNumber node).bits++
      (Encoding.frame node.degree.bits++stream) := by simp [parentRead]
  rw [thirdTarget] at leader
  let leaderRead := Function.update (Function.update parentRead 42 []) 3
    (Encoding.natural.encode (if node.leader then 1 else 0)++
      (Encoding.frame (NodeMap.parentNumber node).bits++(Encoding.frame node.degree.bits++stream)))
  have level := frame_executes_updates 61 (40:Fin 64) 3 49 (by decide) (by decide) (by decide)
    leaderRead (by simp [leaderRead,parentRead,degreeRead,moved,stripped,counted,read,NodeMap.labelsResult,empty])
  have levelAt : leaderRead 40=node.level.bits := by
    simp [leaderRead,parentRead,degreeRead,moved,stripped,counted,read,NodeMap.labelsResult]
  have fourthTarget : leaderRead 3=Encoding.natural.encode (if node.leader then 1 else 0)++
      (Encoding.frame (NodeMap.parentNumber node).bits++(Encoding.frame node.degree.bits++stream)) := by
    simp [leaderRead]
  rw [levelAt,fourthTarget] at level
  have final : Function.update (Function.update leaderRead 40 []) 3
      (Encoding.frame node.level.bits++(Encoding.natural.encode (if node.leader then 1 else 0)++
        (Encoding.frame (NodeMap.parentNumber node).bits++(Encoding.frame node.degree.bits++stream))))=
      Function.update (Function.update store 0 []) 3 (Encoding.sequence Encoding.natural node.key) := by
    rw [Executable.sequence_key]
    funext r
    fin_cases r <;> simp [leaderRead,parentRead,degreeRead,moved,stripped,counted,read,
      NodeMap.labelsResult,Encoding.natural,NodeMap.parentNumber,
      stream,List.append_assoc,empty]
  rw [final] at level
  have executed := labels.sequence (header.sequence (erase.sequence (moveStream.sequence
    (degree.sequence (parent.sequence (leader.sequence level))))))
  convert executed using 1 <;> first | rfl | (dsimp only [keyBudget,stream];omega)
end Counting.StackMachine.DagUpdate.Key
end


