-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_fixed_scale_scoped_query_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:05:51.029213+00:00
-- url     : https://prove2.me/submissions/ca587fc8-4807-450a-9256-2781bdc87a22

import Definitions.hex_80.hex_49.Def_DynApproxIdx_Main_NativeRunScopedQueryDirectory
import Theorems.hex_db.hex_9f.Thm_DynApproxIdx_Main_native_execute_framed_query_directory_step
import Theorems.hex_e4.hex_7a.Thm_DynApproxIdx_Main_native_execute_scoped_query_directory_step
import Theorems.hex_0f.hex_fe.Thm_DynApproxIdx_Main_native_run_alternating_query_directory

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeRunFramedQueryDirectory
open DynApproxIdx.Main.NativeRunScopedQueryDirectory
open DynApproxIdx.Main.FixedScaleQueryArena (frame)
open DynApproxIdx.Main.NativeRunQueryDirectory (mode modeAt modeEnd)

private theorem modePC (pc : ℕ) (m : NativeNumericFormation.Pass) :
    NativeFramedQueryDirectoryStep.endAt m (modeAt pc stage m)=modeEnd pc stage m := by
  rw [←native_execute_framed_query_directory_step.2]
  cases m <;> rfl

theorem solution : NativeRunScopedQueryDirectory.Spec := by
  intro σ w U H N depth j pc rate P η I s trial placed le inv pcAt
  obtain ⟨uLarge,fFit,hFit,wMin,wRoute⟩:=trial.room
  have floor : 128 ≤ frame U H := by unfold frame FixedScaleQueryArena.limit;omega
  have input : NativeRunQueryDirectory.Input σ (frame U H) H pc (rateAt rate) stage P η I := by
    refine ⟨⟨floor,by omega,hFit,wMin,wRoute⟩,trial.counters,trial.preserve,?_⟩
    intro i hi c ih atC there
    obtain ⟨cost,u,v,q,names,nodes,root,done,L',budget,layout,coins,ready,measured,atD,idx,_,
      frameD,coinD,inD,outD,early,peak⟩:=native_execute_scoped_query_directory_step.1 σ w U H N i depth rate
        (modeAt pc stage (mode i)) (mode i) η P c (trial.ready i hi c ih) atC there
    refine ⟨cost,?_,atD.trans (modePC pc (mode i)),?_,inD,outD,early⟩
    · apply budget.trans
      have l : ((NativeFramedQueryDirectoryStep.bind (mode i)).emit.size+2) ≤
          max ((NativeFramedQueryDirectoryStep.bind .runs).emit.size+2) ((NativeFramedQueryDirectoryStep.bind .pairs).emit.size+2) := by
        cases mode i <;> first | exact le_max_left _ _ | exact le_max_right _ _
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _) _
    · exact trial.publish i hi c ih u v _ q names nodes root done L' layout coins ready measured idx frameD coinD inD outD
  exact native_run_alternating_query_directory σ w (frame U H) H j pc (rateAt rate) stage P η I s input placed le inv pcAt
