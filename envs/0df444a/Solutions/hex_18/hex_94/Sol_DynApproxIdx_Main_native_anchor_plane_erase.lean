-- Prove2me | solution 1 for DynApproxIdx.Main.native_anchor_plane_erase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:19:21.168137+00:00
-- url     : https://prove2.me/submissions/37f1f966-46be-43ba-a7e4-56fa2ccaa246

import Theorems.hex_87.hex_f4.Thm_DynApproxIdx_Main_RangeTree_RAM_erase_bounded_trace
import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
import Theorems.hex_c2.hex_34.Thm_DynApproxIdx_Main_native_disjoint_range_table_execution
import Theorems.hex_2a.hex_7c.Thm_DynApproxIdx_Main_native_register_rectangle_witness
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem high (b k a:ℕ):128 ≤ cell b k a:=by unfold cell;omega
private theorem addrHi (f l b j:ℕ):128 ≤ addr f l b j:=by unfold addr;omega
private theorem extract {base bank:ℕ} {t:NatState} (b:t.mem 59=base) (k:t.mem 58=bank) :
    Image base bank (localState base bank t) t:=by
  refine ⟨rfl,rfl,b,k,?_,?_⟩
  · intro j h;simp [localState,show j<128 by omega]
  · intro a ha;simp [localState,Nat.not_lt_of_ge ha]
private theorem liftLayout {base bank:ℕ} {s t:NatState} {pts:Points} {S:Set ℕ}
    (img:Image base bank s t) (rep:Layout s.mem pts S):Layout (localState base bank t).mem pts S:=by
  have field (f l b i:ℕ):(localState base bank t).mem (addr f l b i)=s.mem (addr f l b i):=by
    simp [localState,Nat.not_lt_of_ge (addrHi f l b i),img.heap _ (addrHi ..)]
  have four:(localState base bank t).mem 4=s.mem 4:=img.reg 4 (by decide)
  simpa only [Layout,field,four] using rep
private noncomputable instance decRoom (c:Cmd):Decidable c.room:=by
  induction c <;>simp only [Cmd.room] <;>infer_instance
private theorem splitInput {R n r x:ℕ} (body:Cmd) (s t:NatState) (reg:s.mem r=x)
    (path:BEval R (.seq (.read r) body) (transcripts s [x] []) n t):
    ∃m,1+m=n ∧ BEval R body (transcripts s [] []) m t:=by
  cases path with
  | seq first rest=>
    cases first with
    | read eq bd=>
      change [_]=_::_ at eq
      obtain ⟨rfl,rfl⟩:=List.cons.inj eq
      refine ⟨_,rfl,?_⟩
      simpa [transcripts,NatState.put,←reg] using rest
theorem sameStreams {c:Cmd} {R n:ℕ} {s t:NatState} (steps:BEval R c s n t) (clean:silent c=true)
    (xs ys:List ℕ):BEval R c (transcripts s xs ys) n (transcripts t xs ys) := by
  induction steps with
  | skip=>exact .skip _
  | set ok=>exact .set ok
  | store a b e=>exact .store a b e
  | read =>contradiction
  | write =>contradiction
  | seq a b ia ib=>exact .seq (ia (Bool.and_eq_true_iff.mp clean).1) (ib (Bool.and_eq_true_iff.mp clean).2)
  | yes ok test next ih=>exact .yes ok test (ih (Bool.and_eq_true_iff.mp clean).1)
  | no ok test next ih=>exact .no ok test (ih (Bool.and_eq_true_iff.mp clean).2)
  | stop ok test=>exact .stop ok test
  | more ok test body tail ib it=>exact .more ok test (ib clean) (it clean)
theorem solution :
    ∃D:ℕ,∀ (pts:Points) (active:Set ℕ) (i base bank σ w pc:ℕ) (s:NatState) (P:Program)
      (ω:ℕ→BitVec w) (st:Config w),active ⊆ {j | j<pts.length} → i∈active →
      AnchorPlaneOperations.Ready base bank s pts active → BoundedWords (pointWords pts) σ →
      BoundedWords (RROp.del i).words σ → base<cap σ → bank<cap σ →
      s.mem 59=base → s.mem 58=bank → s.mem 50=i →
      (8*(AnchorPlaneOperations.erase.degree+1))*Nat.clog 2 (σ+3) ≤ w →
      st.pc=pc → At P pc (AnchorPlaneOperations.erase.emit.code pc) → Matches s (view st) →
      ∃ (j:ℕ) (v:NatState), j ≤ D*(H pts.length)^2 ∧
        (run P ω st j).pc=pc+AnchorPlaneOperations.erase.emit.size ∧ Matches v (view (run P ω st j)) ∧
        AnchorPlaneOperations.Ready base bank v pts ((RROp.del i).apply active) ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀other,other≠bank → ∀a,v.mem (cell base other a)=s.mem (cell base other a)) ∧
        (∀h<j,¬IsCompleted P (run P ω st h)) ∧
        ∀h ≤ j,(run P ω st h).coinPos=st.coinPos ∧ usedCells (run P ω st h) ≤ usedCells st+h := by
  obtain ⟨D,spec⟩:=erase_bounded_trace
  refine ⟨(AnchorPlaneOperations.erase.emit.size+2)*D,?_⟩
  intro pts active i base bank σ w pc s P ω st range live prepared hw del fitB fitK baseReg bankReg idx wide entry code start
  let src:=localState base bank s
  let tmp:=transcripts src [i] []
  have idx':src.mem 50=i:=idx
  obtain ⟨n,t,trace,nt,_,rep⟩:=spec pts active i σ tmp range live hw del rfl prepared.1
  change BEval (cap σ) (.seq (.read 50) eraseBody) tmp n t at trace
  obtain ⟨m,eq,rest⟩:=splitInput eraseBody src t idx' trace
  let post:=transcripts t s.input s.output
  have actual:BEval (cap σ) eraseBody src m post:=sameStreams rest (by decide) s.input s.output
  have room:AnchorPlaneOperations.erase.room:=by decide
  obtain ⟨j,u,_,img,away,cost,pc',state,_,inside,frame⟩:=native_disjoint_range_table_execution
    eraseBody base bank σ w pc m src post s P ω st (by decide) room fitB fitK wide actual (extract baseReg bankReg) entry code start
  have other (k:ℕ) (ne:k≠bank) (a:ℕ):u.mem (cell base k a)=s.mem (cell base k a):=by
    apply away
    refine ⟨by have:=high base k a;omega,?_⟩
    intro b hb e
    have pair : Nat.pair k a=Nat.pair bank b:=Nat.add_left_cancel e
    exact ne (Nat.pair_eq_pair.mp pair).1
  refine ⟨j,u,cost.trans ?_,pc',state,⟨liftLayout img rep,?_⟩,img.input,img.output,other,inside,frame⟩
  · rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by omega)
  · intro j hj;exact (other (bank+1) (by omega) (128+j)).trans (prepared.2 j hj)
