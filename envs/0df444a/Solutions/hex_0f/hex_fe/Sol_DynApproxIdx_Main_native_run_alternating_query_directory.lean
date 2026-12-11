-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_alternating_query_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:30:41.689467+00:00
-- url     : https://prove2.me/submissions/13e729ac-afa0-43c5-be5c-f687c1e89f3d

import Definitions.hex_6f.hex_a5.Def_DynApproxIdx_Main_NativeRunQueryDirectory
import Theorems.hex_f2.hex_79.Thm_DynApproxIdx_Main_native_select_next_query_parse_pass

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRunQueryDirectory
open DynApproxIdx.Main.NativeNumericFormation (Pass)

set_option maxHeartbeats 1900000

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem oneTime {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    run P η s (i+1)=step P η (run P η s i) := by rw [consecutive];rfl

set_option maxHeartbeats 1500000 in
private theorem next_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) :
    usedCells (step P ω s) ≤ usedCells s+1 := by
  have one (i : ℕ) (v : BitVec w) :
      usedCells (s.assign i v) ≤ usedCells s+1 := by
    refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
    intro j h
    by_cases e : j=i
    · simp [e]
    · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne e] using h
  have persist (t : Config w) (e : t.mem=s.mem) : usedCells t ≤ usedCells s+1 := by simp [usedCells,e]
  cases a : P[s.pc]? with
  | none => simpa [step,a] using persist s rfl
  | some op =>
    cases op <;> simp only [step,a]
    all_goals first | apply one | apply persist _ rfl | (split <;> first | apply one | exact persist _ rfl)

private theorem run_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    usedCells (run P ω s i) ≤ usedCells s+i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [consecutive]
    change usedCells (step P ω _) ≤ _
    exact (next_cells P ω _).trans (by simpa only [Nat.cast_succ,←add_assoc] using add_le_add_left ih 1)

private theorem splitLayout {P : Program} {pc : ℕ} {stage : Pass → ℕ → Program} (h : At P pc (code pc stage)) :
    At P pc (NativeQueryLevelRoute.code pc (atPairs pc stage) (endAt pc stage)) ∧
    (∀m,At P (modeAt pc stage m) (stage m (modeAt pc stage m))) ∧
    ∀m,P[modeEnd pc stage m]?=some (.jmp pc) := by
  unfold NativeRunQueryDirectory.code at h
  have router := leftAt h
  have following := afterAt h
  have len : pc+(NativeQueryLevelRoute.code pc (atPairs pc stage) (endAt pc stage)).length=atRuns pc := by
    simp [NativeQueryLevelRoute.code,NativeQueryLevelRoute.route,atRuns,NativeQueryLevelRoute.runsAt,blen,Nat.add_assoc]
  rw [len] at following
  have runs := leftAt following
  have afterRuns := afterAt following
  change At P (runsEnd pc stage) ([.jmp pc]++(stage .pairs (atPairs pc stage)++[.jmp pc])) at afterRuns
  have jump1 : P[runsEnd pc stage]?=some (.jmp pc) := by simpa using afterRuns 0 (by simp)
  have followingPairs := afterAt afterRuns
  change At P (atPairs pc stage) _ at followingPairs
  have pairs := leftAt followingPairs
  have afterPairs := afterAt followingPairs
  have jump2 : P[pairsEnd pc stage]?=some (.jmp pc) := by simpa [pairsEnd] using afterPairs 0 (by simp)
  refine ⟨router,?_,?_⟩
  · intro m
    cases m <;> assumption
  · intro m
    cases m <;> assumption

private theorem walk {σ w f H pc rate : ℕ} {stage : Pass → ℕ → Program}
    (P : Program) (η : ℕ → BitVec w) (I : ℕ → Config w → Prop)
    (ready : Input σ f H pc rate stage P η I)
    (route : At P pc (NativeQueryLevelRoute.code pc (atPairs pc stage) (endAt pc stage)))
    (stages : ∀m,At P (modeAt pc stage m) (stage m (modeAt pc stage m)))
    (jump : ∀m,P[modeEnd pc stage m]?=some (.jmp pc))
    (j : ℕ) (s : Config w) (lo : j ≤ H) (inv : I j s) (entry : s.pc=pc) :
    ∃ (cost : ℕ),cost ≤ allowance H j rate ∧ let d:=run P η s cost
      d.pc=endAt pc stage ∧ I H d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i<cost,¬IsCompleted P (run P η s i) := by
  obtain ⟨fLow,frameFit,hFit,wLow,wide⟩:=ready.room
  obtain ⟨fAt,jAt,hAt⟩:=ready.counters j lo s inv
  obtain ⟨a,aBound,p₁,ai,ao,heapA,earlyA,coinsA⟩:=native_select_next_query_parse_pass
    σ w f j H pc (atPairs pc stage) (endAt pc stage) P η s fLow frameFit lo hFit wLow wide fAt jAt hAt entry route
  let aState:=run P η s a
  have live := ready.preserve j lo s aState inv ai ao (coinsA _ le_rfl).1 heapA
  by_cases inRange : j < H
  · have chosen : aState.pc=modeAt pc stage (mode j) := by
      by_cases even : j%2=0 <;> simpa [mode,modeAt,inRange,even,atRuns] using p₁
    obtain ⟨b,bBound,p₂,next,bi,bo,earlyB⟩:=ready.advance j inRange aState live chosen (stages (mode j))
    let bState:=run P η aState b
    have target : P[bState.pc]?=some (.jmp pc) := p₂.symm ▸ jump (mode j)
    let back:={bState with pc:=pc}
    have backStep : step P η bState=back := by simp [step,target,back]
    have backPrefix : run P η s (a+b+1)=back := by
      rw [oneTime,consecutive]
      exact backStep
    have nextAt : I (j+1) back := ready.preserve (j+1) (by omega) bState back next rfl rfl rfl (fun _ _ _=>rfl)
    obtain ⟨c,cBound,last,endInv,ci,co,earlyC⟩:=walk P η I ready route stages jump (j+1) back (by omega) nextAt rfl
    have out : run P η s (a+b+1+c)=run P η back c := by rw [consecutive,backPrefix]
    have total : a+b+1+c≤allowance H j rate := by
      unfold allowance at cBound ⊢
      rw [show H-j=(H-(j+1))+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    refine ⟨a+b+1+c,total,out ▸ last,out ▸ endInv,?_,?_,?_⟩
    · rw [out]
      exact ci.trans (bi.trans ai)
    · rw [out]
      exact co.trans (bo.trans ao)
    · intro i small
      by_cases first : i<a
      · exact earlyA _ first
      · by_cases inside : i<a+b
        · rw [show i=a+(i-a) by omega,consecutive]
          exact earlyB _ (by omega)
        · by_cases atJump : i=a+b
          · rw [atJump,consecutive]
            rintro ⟨⟨r,h⟩,_⟩
            change P[bState.pc]?=some (.read r) at h
            rw [target] at h
            exact Instr.noConfusion (Option.some.inj h)
          · rw [show i=(a+b+1)+(i-(a+b+1)) by omega,consecutive,backPrefix]
            exact earlyC _ (by omega)
  · have eq : j=H := by omega
    have last : aState.pc=endAt pc stage := by simpa [inRange] using p₁
    exact ⟨a,by simpa only [allowance,eq,Nat.sub_self,Nat.zero_mul,Nat.zero_add] using aBound,
      last,eq ▸ live,ai,ao,earlyA⟩
termination_by H-j
decreasing_by omega

theorem solution : NativeRunQueryDirectory.Spec := by
  intro σ w f H j pc rate stage P η I s ready installed bound entry start
  obtain ⟨router,levels,steps⟩:=splitLayout installed
  obtain ⟨n,timing,exit,inv,inp,out,early⟩:=walk P η I ready router levels steps j s bound entry start
  exact ⟨n,timing,exit,inv,inp,out,early,fun i hi=>(run_cells P η s i).trans
    (add_le_add_right (ENat.natCast_le_natCast.mpr hi) _)⟩
