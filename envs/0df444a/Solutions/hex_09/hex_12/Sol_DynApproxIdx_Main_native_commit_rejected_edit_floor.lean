-- Prove2me | solution 1 for DynApproxIdx.Main.native_commit_rejected_edit_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:22:23.33867+00:00
-- url     : https://prove2.me/submissions/ea88e7e4-8793-4f0a-93c4-5b510491b945

import Definitions.hex_0e.hex_d7.Def_DynApproxIdx_Main_NativeCommitRejectedEditFloor
import Theorems.hex_5d.hex_7a.Thm_DynApproxIdx_Main_native_run_rejected_edit_floor
import Theorems.hex_6a.hex_0c.Thm_DynApproxIdx_Main_native_transport_raw_base_edit_image
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_d5.hex_1e.Thm_DynApproxIdx_Main_native_commit_fixed_scale_operation

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeCommitRejectedEdit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFallbackEditFrame (base rootCell)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell commitCell commitTime)
open DynApproxIdx.Main.FixedScaleController (observe header directory)
open DynApproxIdx.Main.NativeRawBasePublish (changed)
open DynApproxIdx.Main.NativeRawBaseEditFrame (kept)
set_option maxHeartbeats 1500000

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem firstComplete {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (t : ℕ)
    (done : IsCompleted P (run P η s t)) (earlier : ∀j<t,¬IsCompleted P (run P η s j)) :
    complete P η s=some (run P η s t) ∧ time P η s=(t : ℕ∞) := by
  classical
  have reached : ∃n,IsCompleted P (run P η s n) := ⟨t,done⟩
  have eq : Nat.find reached=t := le_antisymm (Nat.find_min' reached done)
    (Nat.le_of_not_gt (fun h=>earlier _ h (Nat.find_spec reached)))
  refine ⟨?_,?_⟩
  · simp [complete,reached,eq]
  · unfold time
    refine le_antisymm (iInf_le_of_le t (iInf_le_of_le done le_rfl)) (le_iInf (fun j=>le_iInf (fun h=>?_)))
    exact ENat.natCast_le_natCast.mpr (Nat.le_of_not_gt (fun h0=>earlier _ h0 h))

theorem solution : NativeCommitRejectedEditFloor.Spec := by
  intro σ w B top a b tmp wb mid row rb root i count t L e old T s ready input countAt countFit
    width P η pc ret next c entry placement start
  let A:=NativeRunRejectedEdit.program
  obtain ⟨n,endAt,id,u,L',workBound,reserve,spaceBound,mono,flag,executed,image,cfg,extended,sized,data,out,heap⟩:=
    native_run_rejected_edit_floor.1 (cap σ) B top a b tmp wb mid row rb root i t L e old T s ready
  obtain ⟨j,jBound,uPc,agree,early,peak⟩:=native_command_link A native_run_rejected_edit_floor.2 σ w width.1
    s u n executed P η pc c entry placement.edit start
  change (run P η c j).pc=bodyEnd pc at uPc
  let v:=run P η c j
  let x:={v with pc:=ret}
  have jump : run P η v 1=x := by
    change step P η v=x
    simp [step,v,uPc,placement.jump,x]
  obtain ⟨lo,p1,p2,p3,p4,hi⟩:=ready.shape
  have lowCount : 128 ≤ commitCell := by decide
  have countAddress : commitCell < cap σ := by change 130 < cap σ;omega
  have uneditedCount : ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id commitCell := by
    simp [NativeRunRejectedEdit.writes,commitCell,NativeCommitFixedScaleOperation.cell,changed,header,directory,rootCell,base]
    omega
  have xCount : (observe x).mem commitCell=count :=
    (agree.mem _ (Or.inr lowCount)).trans ((heap _ lowCount uneditedCount).trans countAt)
  have xInput : (observe x).input=[] := agree.input.trans (data.trans input)
  obtain ⟨z,zBound,zPc,done,_,_,newCount,inZ,outZ,frameZ,earlyZ,peakZ⟩:=native_commit_fixed_scale_operation
    σ w count ret next P η x (observe x) lowCount countAddress countFit width.2 rfl placement.commit placement.next
    ⟨fun _ _=>rfl,rfl,rfl⟩ xInput xCount
  let total:=j+(1+z)
  let final:=run P η x z
  have whole : run P η c total=final := by
    unfold total final
    rw [consecutive,consecutive,jump]
  have earliest (h : ℕ) (hLt : h < total) : ¬IsCompleted P (run P η c h) := by
    by_cases hBefore : h < j
    · exact (early h hBefore).2.2
    · by_cases atJump : h=j
      · rw [atJump]
        rintro ⟨⟨r,instr⟩,_⟩
        rw [uPc,placement.jump] at instr
        exact Instr.noConfusion (Option.some.inj instr)
      · rw [show h=j+(1+(h-(j+1))) by omega,consecutive,consecutive,jump]
        exact earlyZ _ (by dsimp [total] at hLt;omega)
  obtain ⟨finished,elapsed⟩:=firstComplete P η c total (whole.symm ▸ done) earliest
  have same (a : ℕ) (low : 128 ≤ a) (other : a≠commitCell) : (observe final).mem a=u.mem a :=
    (congrArg BitVec.toNat (frameZ a (Or.inr low) other)).trans (agree.mem a (Or.inr low))
  have keepImage (a : ℕ) (h : kept a) : (observe final).mem a=u.mem a := by
    apply same
    · rcases h with big|small
      · omega
      · simp [header,directory] at small
        omega
    · change a≠130
      rcases h with big|small
      · omega
      · simp [header,directory] at small
        omega
  obtain ⟨result,_⟩:=native_transport_raw_base_edit_image
    (cap σ) B endAt wb rb i id t L' e old T u (observe final) (by omega) (by omega) (by omega) image keepImage
  have sameRoot : (final.mem directory).toNat=u.mem directory := same _ (by decide) (by decide)
  have exactTime : total≤work t old e i id := by
    unfold work total
    have jMax := jBound.trans (Nat.mul_le_mul_left (A.emit.size+2) workBound)
    change z≤commitTime at zBound
    change j ≤ (NativeRunRejectedEdit.program.emit.size+2)*_ at jMax
    omega
  refine ⟨total,endAt,id,L',exactTime,reserve,spaceBound,mono,extended,sized,whole ▸ zPc,finished,elapsed,whole ▸ inZ,?_,
    whole ▸ newCount,?_,whole ▸ result,?_,?_,?_⟩
  · rw [whole,outZ]
    exact agree.output.trans (out.trans start.output.symm)
  · rw [whole]
    exact (same _ (by decide) (by decide)).trans flag
  · rw [whole,sameRoot]
    intro k hk
    have kBound : k<8 := hk
    rw [same _ (by change 128 ≤ 141+k;omega) (by change 141+k≠130;omega)]
    exact cfg k hk
  · intro l high other off
    rw [whole]
    apply BitVec.eq_of_toNat_eq
    exact (same l high other).trans ((heap l high off).trans (start.mem l (Or.inr high)).symm)
  · intro h hBound
    by_cases before : h≤j
    · obtain ⟨coin,space⟩:=peak h before
      exact ⟨coin,space.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by dsimp [total] at exactTime;omega)) _)⟩
    · rw [show h=j+(1+(h-(j+1))) by omega,consecutive,consecutive,jump]
      obtain ⟨coin,space⟩:=peakZ (h-(j+1)) (by dsimp [total] at hBound;omega)
      obtain ⟨coinV,spaceV⟩:=peak j le_rfl
      have zx : x.coinPos=v.coinPos := rfl
      have sx : usedCells x=usedCells v := rfl
      refine ⟨coin.trans (zx.trans coinV),?_⟩
      calc
        usedCells (run P η x (h-(j+1))) ≤ usedCells x+(commitTime : ℕ) := space
        _ ≤ (usedCells c+(j : ℕ∞))+(commitTime : ℕ) := add_le_add_left (sx ▸ spaceV) _
        _ = usedCells c+(j+commitTime : ℕ) := by rw [ENat.natCast_add,add_assoc]
        _ ≤ usedCells c+(work t old e i id : ℕ) :=
          add_le_add_right (ENat.natCast_le_natCast.mpr (by
            have jMax := jBound.trans (Nat.mul_le_mul_left (A.emit.size+2) workBound)
            unfold work
            dsimp [A] at jMax
            omega)) _
