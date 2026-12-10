-- Prove2me | solution 1 for DynApproxIdx.Main.native_walk_mixed_substring_directory
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:19:37.75926+00:00
-- url     : https://prove2.me/submissions/602bb7e4-6a6b-41e6-a2e4-d7c9ec2b4529
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b5.hex_23.Def_DynApproxIdx_Main_NativeMixedFringeWalk
import Theorems.hex_14.hex_49.Thm_DynApproxIdx_Main_native_control_substring_directory_cursor
import Theorems.hex_1e.hex_51.Thm_DynApproxIdx_Main_native_layout_mixed_substring_directory
import Theorems.hex_17.hex_67.Thm_DynApproxIdx_Main_native_step_mixed_substring_directory
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeFringeLayerController SubstringFringeView
open NativeMixedFringeDirectory NativeMixedFringeWalk
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

theorem solution : NativeMixedFringeWalk.Spec := by
  intro w K finish ps p v word s time slack plan here entry
  induction plan with
  | @done v word s ok goal =>
    obtain ⟨hl,hc,clk,xc,sc,r23,r63,rh,wide⟩:=ok
    obtain ⟨codeAt,_,_,_,_,_,_⟩:=native_layout_mixed_substring_directory K.pc K.P here
    obtain ⟨k,kt,pc,frame,di,doo,alive,peak⟩:=native_control_substring_directory_cursor.1 K.σ w K.pc (selectAt K.pc) (exitAt K.pc)
      K.directory.stop K.directory.stop K.directory.header K.P K.ω s hl hc clk xc sc r23 r63 rh wide codeAt entry
    let d:=run K.P K.ω s k
    have re : (d.mem 23).toNat=K.directory.stop := (congrArg BitVec.toNat (frame 23 (.inl (by decide)) (by decide) (by decide))).trans r23
    have stable : Stable s d := ⟨frame,(peak k le_rfl).1,di,doo⟩
    exact ⟨k,v,by simpa using kt,pc.trans (if_neg (Nat.lt_irrefl _)),re,goal d stable,rfl,by simp,di,doo,alive,fun i hi=>by simpa using (peak i hi).2⟩
  | @more op ps p v word s a j Q S time slack md jv jw ready next ih =>
    obtain ⟨k,words,u,z,m,L,t,left,right,kt,qpc,header,frame,coin,result,back,same,qi,qo,alive,peak⟩:=
      native_step_mixed_substring_directory K.σ w K.pc p K.directory a j Q S K.P K.ω s ready here entry
    let q:=run K.P K.ω s k
    have effect : Effect K a p j Q s q := ⟨qpc,header,words,u,z,m,L,t,left,right,frame,coin,result,back,same,qi,qo⟩
    obtain ⟨n,f,nt,dpc,pstop,accepted,tokens,fringe,di,doo,inside,space⟩:=ih q effect qpc
    have nextTokens : j.next.tokens (op.apply word)=op.apply (v.tokens word) := by simpa only [md,jv,jw] using result.2.2.2.2.2.2.2.1
    have nextFringe : j.next.fringe ≤ v.fringe+2 := by simpa only [jv] using result.2.2.2.2.2.2.2.2.1
    have tv : applyPasses (op::ps) word=applyPasses ps (op.apply word) := rfl
    have tt : applyPasses (op::ps) (v.tokens word)=applyPasses ps (op.apply (v.tokens word)) := rfl
    have eq : f.tokens (applyPasses (op::ps) word)=applyPasses (op::ps) (v.tokens word) := by
      rw [tv,tt,tokens,nextTokens]
    have prog := join K.P K.ω s k n (NativeMixedFringeBody.allowance a j) slack ⟨alive,peak⟩ ⟨inside,space⟩
    refine ⟨k+n,f,by omega,?_⟩
    dsimp only
    rw [splitTime K.P K.ω s k n]
    exact ⟨dpc,pstop,by rwa [tv],eq,by simp only [List.length_cons];omega,di.trans qi,doo.trans qo,prog.1,prog.2⟩
