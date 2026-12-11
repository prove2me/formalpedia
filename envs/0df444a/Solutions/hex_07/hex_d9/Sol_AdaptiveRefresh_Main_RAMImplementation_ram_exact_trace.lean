-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_exact_trace
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:32:25.296275+00:00
-- url     : https://prove2.me/submissions/e678024d-9ef7-4209-9988-7f10f2cf5ead

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Theorems.hex_62.hex_c4.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_dispatch_entry
import Theorems.hex_64.hex_ec.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_ready_from_dispatch
import Theorems.hex_de.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_run_from_ready

open VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation
namespace TracePlacement
open OnlinePlacement
def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

private def onlineToCore : OnlineInstruction → ArithmeticInstruction
  | .core i => i
  | _ => .halt

private theorem relocateOnline_toCore (off : ℕ) (ins : OnlineInstruction) :
    onlineToCore (relocateOnline off ins) = relocateArithmetic off (onlineToCore ins) := by
  cases ins <;> simp [relocateOnline, onlineToCore, relocateArithmetic]

private theorem map_relocateOnline_toCore (off : ℕ) (l : OnlineProgram) :
    (l.map (relocateOnline off)).map onlineToCore =
      (l.map onlineToCore).map (relocateArithmetic off) := by
  simp only [List.map_map, Function.comp_def, relocateOnline_toCore]

private theorem arithStep_at_relocated (beforeCore : List ArithmeticInstruction)
    (sub : List ArithmeticInstruction) (suffixCore : List ArithmeticInstruction)
    (q : ArithmeticState) (hq : q.pc < sub.length) (hh : q.halted = false) :
    let full := beforeCore ++ sub.map (relocateArithmetic beforeCore.length) ++ suffixCore
    let q1 := arithmeticStep sub q
    arithmeticStep full (arithmeticAt beforeCore.length q) =
      arithmeticAt beforeCore.length q1 := by
  intro full q1
  have hgetSub : sub[q.pc]? = some sub[q.pc] := List.getElem?_eq_getElem hq
  have hgetFull : full[beforeCore.length + q.pc]? =
      some (relocateArithmetic beforeCore.length sub[q.pc]) := by
    dsimp [full]
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hq]),
      List.getElem?_map, hgetSub]
    rfl
  cases hIns : sub[q.pc] <;>
    simp [q1, arithmeticStep, arithmeticAt, hh, hgetSub, hgetFull, hIns, relocateArithmetic]
  all_goals (try split) <;> try simp [Nat.add_assoc]

theorem placedOnlineProg_step (beforeCode sub suffix : OnlineProgram)
    (n m bk T : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hd : s.done = false) (hh : s.machine.halted = false)
    (hpc : s.machine.pc < sub.length) :
    let full := beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix
    let s1 := onlineStep sub n m bk T η G dec S ω s
    onlineStep full n m bk T η G dec S ω
      {s with machine := arithmeticAt beforeCode.length s.machine} =
      {s1 with machine := arithmeticAt beforeCode.length s1.machine} := by
  intro full s1
  have hgetSub : sub[s.machine.pc]? = some sub[s.machine.pc] := List.getElem?_eq_getElem hpc
  have hgetFull : full[beforeCode.length + s.machine.pc]? =
      some (relocateOnline beforeCode.length sub[s.machine.pc]) := by
    dsimp [full]
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hpc]),
      List.getElem?_map, hgetSub]
    rfl
  have hguard1 : ¬ (s.done = true ∨ (arithmeticAt beforeCode.length s.machine).halted = true) := by
    simp [arithmeticAt, hd, hh]
  have hguard2 : ¬ (s.done = true ∨ s.machine.halted = true) := by
    simp [hd, hh]
  cases hIns : sub[s.machine.pc] with
  | core op =>
    have hcoreFull : full.map onlineToCore =
        beforeCode.map onlineToCore ++
          (sub.map onlineToCore).map (relocateArithmetic (beforeCode.map onlineToCore).length) ++
          suffix.map onlineToCore := by
      rw [show full = beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix from rfl]
      rw [List.map_append, List.map_append, map_relocateOnline_toCore, List.length_map]
    have har := arithStep_at_relocated (beforeCode.map onlineToCore) (sub.map onlineToCore)
      (suffix.map onlineToCore) s.machine (by simpa using hpc) hh
    dsimp only at har
    rw [← hcoreFull, List.length_map] at har
    have hfull_eq : (full.map fun ins => match ins with | .core o => o | _ => .halt) =
        full.map onlineToCore := rfl
    have hsub_eq : (sub.map fun ins => match ins with | .core o => o | _ => .halt) =
        sub.map onlineToCore := rfl
    simp only [s1, onlineStep]
    rw [if_neg hguard1, if_neg hguard2]
    simp only [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, hfull_eq, hsub_eq]
    exact congrArg (fun m => {s with machine := m, work := s.work + 1}) har
  | inputNat d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | inputReal d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | updateNat d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | updateReal d a =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | uniform d =>
    simp only [s1, onlineStep]; rw [if_neg hguard1, if_neg hguard2]
    simp [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, Nat.add_assoc]
  | yield =>
    have hro : readOutput (arithmeticAt beforeCode.length s.machine) = readOutput s.machine := rfl
    simp only [s1, onlineStep]
    rw [if_neg hguard1, if_neg hguard2]
    simp only [arithmeticAt, hgetSub, hgetFull, hIns, relocateOnline, readOutput, List.length_append,
      List.length_singleton]
    by_cases hT : T ≤ s.outputs.length
    · have hT' : T + 1 ≤ s.outputs.length + 1 := by omega
      simp [hT', arithmeticAt, Nat.add_assoc]
    · have hT' : ¬ T + 1 ≤ s.outputs.length + 1 := by omega
      simp only [hT', ↓reduceIte]
      cases hdel : deliver n m bk dec s.G _ <;> simp [arithmeticAt, Nat.add_assoc]

private def shifted (off : ℕ) (s : InteractionState) : InteractionState := {s with machine := arithmeticAt off s.machine}

 /-- Relocating an online program preserves its whole trace, including the
histories passed to the strategy at yields. The caller supplies the executable
PC range up to the stopping time. -/
theorem iterate (beforeCode sub suffix : OnlineProgram)
    (n m bk T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState)
    (hfit : ∀ j < k, let v := (onlineStep sub n m bk T η G dec S ω)^[j] s
      v.done = false → v.machine.halted = false → v.machine.pc < sub.length) :
    let full := beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix
    let v := (onlineStep sub n m bk T η G dec S ω)^[k] s
    (onlineStep full n m bk T η G dec S ω)^[k]
        {s with machine := arithmeticAt beforeCode.length s.machine} =
      {v with machine := arithmeticAt beforeCode.length v.machine} := by
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    let v := (onlineStep sub n m bk T η G dec S ω)^[k] s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun j hj => hfit j (by omega))]
    change onlineStep _ n m bk T η G dec S ω (shifted beforeCode.length v) = shifted beforeCode.length (onlineStep sub n m bk T η G dec S ω v)
    by_cases hd : v.done = false
    · by_cases hh : v.machine.halted = false
      · exact placedOnlineProg_step beforeCode sub suffix n m bk T η G dec S ω v hd hh
          (hfit k (by omega) hd hh)
      · have ht : v.machine.halted = true := by simpa using hh
        unfold shifted
        simp [onlineStep, arithmeticAt, ht]
    · have ht : v.done = true := by simpa using hd
      unfold shifted
      simp [onlineStep, arithmeticAt, ht]

/-- A successful block execution supplies its own PC range proof. Fetching
past the block would halt the machine, and every later step would preserve it. -/
theorem iterate_of_running (beforeCode sub suffix : OnlineProgram)
    (n m bk T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState)
    (hrun : ((onlineStep sub n m bk T η G dec S ω)^[k] s).machine.halted = false) :
    let full := beforeCode ++ sub.map (relocateOnline beforeCode.length) ++ suffix
    let v := (onlineStep sub n m bk T η G dec S ω)^[k] s
    (onlineStep full n m bk T η G dec S ω)^[k]
        {s with machine := arithmeticAt beforeCode.length s.machine} =
      {v with machine := arithmeticAt beforeCode.length v.machine} := by
  apply iterate
  intro j hj
  let step := onlineStep sub n m bk T η G dec S ω
  let v := step^[j] s
  change v.done = false → v.machine.halted = false → v.machine.pc < sub.length
  intro hd hh
  by_contra hpc
  have he := List.getElem?_eq_none (l := sub) (i := v.machine.pc) (by omega)
  have hstop : (step v).machine.halted = true := by simp [step,onlineStep,hd,hh,he]
  have hfreeze : step (step v) = step v := by
    change onlineStep sub n m bk T η G dec S ω (step v) = step v
    simp [onlineStep,hstop]
  have hfrozen : ∀ l : ℕ, step^[l] (step v) = step v := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply',ih,hfreeze]
  have hfinal : step^[k] s = step v := by
    rw [show k = (k-(j+1))+(j+1) by omega,Function.iterate_add_apply,
      Function.iterate_succ_apply']
    exact hfrozen _
  change (step^[k] s).machine.halted = false at hrun
  rw [hfinal,hstop] at hrun
  contradiction
end TracePlacement
open TracePlacement
private def traceSuffix (K : ℕ) : OnlineProgram :=
  [.core (.natConst 132 0), .core (.natConst 133 1), .core (.realConst 131 1),
   .core (.realSub 131 131 40), .core (.jump 274)] ++
  (initialScanProgram []).map (OnlinePlacement.relocateOnline 206) ++
  sampledDirectoryCode.map (OnlineInstruction.core ∘ relocateArithmetic 277) ++
  (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) ++
  heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) ++
  sampledLoopTail

private theorem traceLayout (K : ℕ) : sampledRefreshProgram K =
    exactEntryPrefix K ++ exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ traceSuffix K := by
  simp only [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail, forestInitTail,
    indexedScanFront, sampledScanFront, traceSuffix, scanPrefix, scanSetup, List.append_assoc]

private theorem exactTrace (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) :
    ∃ first ≤ 47+25*G.length + (12*n+15*G.length+8+
        (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32))+11+22*G.length,
      ∃ k, let s := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
           s.done = true ∧ s.outputs ≠ [] ∧ (∀ j o, s.outputs[j]? = some o → o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first + 27*j) := by
  let P := sampledRefreshProgram K
  obtain ⟨i,hi,hpc,hwork,hrun₀,hzero,hactive,hlive,hout⟩ := ram_exact_dispatch_entry K n m T η G S ω hg hm hw hη hex
  let s := interaction P n m 0 T η G true S ω i
  change s.machine.pc = 143 at hpc
  let seed := {s with machine := {s.machine with pc := 0}}
  let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
  let j := 10+22*G.length
  let v := step^[j] seed
  obtain ⟨hr,hvG,hvout,hvwork⟩ :=
    exactStorage_ready_from_dispatch n m T η G S ω seed rfl hrun₀ hzero hactive hlive hout hg hw
  obtain ⟨r,_,hd,hh,hn,hhist⟩ := exactStorage_run_from_ready n m T (3*G.length+1)
    η G S ω v hr hg hvG hvout
  let z := step^[r+j] seed
  have hz : z = step^[r] v := Function.iterate_add_apply _ _ _ _
  have hrun : z.machine.halted = false := hz ▸ hh
  have he := TracePlacement.iterate_of_running (exactEntryPrefix K) exactStorageOnlineProgram (traceSuffix K)
    n m 0 T (r+j) η G true S ω seed hrun
  have hlen : (exactEntryPrefix K).length = 143 := rfl
  have hstart : {seed with machine := TracePlacement.arithmeticAt (exactEntryPrefix K).length seed.machine} = s := by
    simp [seed,TracePlacement.arithmeticAt,hlen,←hpc]
  dsimp only at he
  rw [hstart,hlen,← traceLayout] at he
  have final : interaction P n m 0 T η G true S ω ((r+j)+i) =
      {z with machine := TracePlacement.arithmeticAt 143 z.machine} := by
    unfold interaction
    rw [Function.iterate_add_apply]
    exact he
  refine ⟨v.work+1,?_,(r+j)+i,?_⟩
  · change v.work = seed.work+10+22*G.length at hvwork
    change s.work = i at hwork
    have hs' : seed.work = i := hwork
    omega
  · change (interaction P n m 0 T η G true S ω ((r+j)+i)).done = true ∧ _
    rw [final]
    exact ⟨hz ▸ hd,hz ▸ hn,hz ▸ hhist⟩


end AdaptiveRefresh.Main.RAMImplementation
open AdaptiveRefresh.Main
open AdaptiveRefresh.Main.RAMImplementation in
theorem solution (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) :
    ∃ first ≤ 47+25*G.length + (12*n+15*G.length+8+
        (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32))+11+22*G.length,
      ∃ k, let s := interaction (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω k
           s.done = true ∧ s.outputs ≠ [] ∧ (∀ j o, s.outputs[j]? = some o → o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first + 27*j) := RAMImplementation.exactTrace K n m T η G S ω hg hm hw hη hex
