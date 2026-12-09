-- Prove2me | solution 1 for DynApproxIdx.Main.native_anchor_plane_witness
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:19:23.55998+00:00
-- url     : https://prove2.me/submissions/678777d5-d345-4b5d-af2e-a937241f19df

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
private theorem prefixCode {P x y:Program} {pc:ℕ} (h:At P pc (x++y)):At P pc x:=by
  intro i hi;rw [h i (by simp;omega),List.getElem?_append_left hi]
private theorem pointFit {pts:Points} {σ i:ℕ} (hw:BoundedWords (pointWords pts) σ) (hi:i<pts.length) :
    (point pts i).2.2 ≤ σ:=by
  let p:=pts[i]
  have val:point pts i=p:=by simp [point,List.getElem?_eq_getElem hi,p]
  rw [val];apply hw;exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,List.getElem_mem hi,by simp⟩)
private theorem resolveRun (b k R:ℕ) (u:NatState) (hit:Option ℕ) (pts:Points)
    (base:u.mem 59=b) (bank:u.mem 58=k) (code:u.mem 57=(hit.map Nat.succ).getD 0)
    (ids:IDs b k u.mem pts) (small:∀i,hit=some i → i<pts.length ∧ i+1<R ∧ (point pts i).2.2<R)
    (hb:b<R) (hk:k<R) (big:128<R):
    ∃n v,BEval R resolve u n v ∧ n≤2 ∧ v.mem 57=((hit.map (fun i=>(point pts i).2.2)).map Nat.succ).getD 0 ∧
      v.input=u.input ∧ v.output=u.output ∧ ∀j,j≠57 → v.mem j=u.mem j:=by
  cases hit with
  | none=>
    have no:u.mem 57=0:=code
    exact ⟨1,u,.no ⟨by change 0<R;omega,⟨Or.inl (by decide),no ▸ (by omega)⟩⟩ (by change u.mem 57≤0;omega) (.skip _),by decide,no,rfl,rfl,by simp⟩
  | some i=>
    obtain ⟨inside,capI,capId⟩:=small i rfl
    have r:u.mem 57=i+1:=code
    let value:=(point pts i).2.2
    let P:=target true (128+(reg 57-1))
    have offset:(reg 57-1:Expr).eval u.mem=i:=by change u.mem 57-1=i;omega
    have offsmall:(reg 57-1:Expr).small R u.mem:=⟨⟨Or.inl (by decide),r ▸ capI⟩,by change 1<R;omega⟩
    have index:P.eval u.mem=identifier b k i:=by simp [P,target,Expr.eval,Op.nat,offset,base,bank,identifier,cell]
    have sm:P.small R u.mem:=by
      exact ⟨⟨⟨Or.inl (by decide),base ▸ hb⟩,big⟩,⟨⟨Or.inl (by decide),bank ▸ hk⟩,by change 1<R;omega⟩,big,offsmall⟩
    have ext:Outside 64 (P.eval u.mem):=Or.inr (index ▸ high b (k+1) (128+i))
    have read:u.mem (P.eval u.mem)=value:=index ▸ ids i inside
    have write:BEval R (.set 57 (.load P+1)) u 1 (u.put 57 (value+1)):=by
      have ex:(.load P+1:Expr).eval u.mem=value+1:=by simp [Expr.eval,Op.nat,read]
      rw [←ex];exact .set ⟨⟨sm,ext,read ▸ capId⟩,by change 1<R;omega⟩
    exact ⟨2,_,.yes ⟨by change 0<R;omega,⟨Or.inl (by decide),r ▸ capI⟩⟩ (by change 0<u.mem 57;omega) write,le_rfl,by simp [NatState.put,value],rfl,rfl,fun j ne=>by simp [NatState.put,Function.update_of_ne ne]⟩

theorem solution (pts:Points) (active:Set ℕ) (a b c d base bank σ w pc:ℕ) (s:NatState) (P:Program)
    (ω:ℕ→BitVec w) (st:Config w) (ready:AnchorPlaneOperations.Ready base bank s pts active)
    (hw:BoundedWords (pointWords pts) σ) (bounds:BoundedWords (RROp.report a b c d).words σ)
    (baseFit:base<cap σ) (bankFit:bank<cap σ) (rBase:s.mem 59=base) (rBank:s.mem 58=bank)
    (ra:s.mem 51=a) (rb:s.mem 52=b) (rc:s.mem 53=c) (rd:s.mem 54=d)
    (wide:(8*(AnchorPlaneOperations.lookup.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (entry:st.pc=pc) (code:At P pc (AnchorPlaneOperations.lookup.emit.code pc)) (start:Matches s (view st)) :
    ∃ (j:ℕ) (hit:Option ℕ) (v:NatState),j ≤ (AnchorPlaneOperations.lookup.emit.size+2)*(3+200*(H pts.length)^2) ∧
      (run P ω st j).pc=pc+AnchorPlaneOperations.lookup.emit.size ∧ Matches v (view (run P ω st j)) ∧
      v.input=s.input ∧ v.output=s.output ∧ AnchorPlaneOperations.Ready base bank v pts active ∧
      v.mem 57=((hit.map (fun i=>(point pts i).2.2)).map Nat.succ).getD 0 ∧
      (∀i,hit=some i → i∈inRect pts active a b c d) ∧ (hit=none ↔ inRect pts active a b c d=∅) ∧
      (∀i,128 ≤ i → v.mem i=s.mem i) ∧
      (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i≤j,(run P ω st i).coinPos=st.coinPos := by
  let src:=localState base bank s
  have orig:=extract rBase rBank
  obtain ⟨n,hit,t,path,budget,inp,out,rep,unchanged,result,sound,empty,_⟩:=
    native_register_rectangle_witness pts active a b c d σ src hw bounds ra rb rc rd ready.1
  have room:(embedCmd localQuery).room:=by decide
  have small:(8*((embedCmd localQuery).degree+1))*Nat.clog 2 (σ+3) ≤ w:=
    (Nat.mul_le_mul_right _ (by change 8*((embedCmd localQuery).degree+1) ≤ 8*(AnchorPlaneOperations.lookup.degree+1);decide)).trans wide
  have prefix_:At P pc ((embedCmd localQuery).emit.code pc):=prefixCode (y:=resolve.emit.code (pc+(embedCmd localQuery).emit.size)) code
  obtain ⟨_,u,exec,img,away,_,_,_,_,_,_⟩:=
    native_disjoint_range_table_execution localQuery base bank σ w pc n src t s P ω st (by decide) room baseFit bankFit small path orig entry prefix_ start
  have equal (j:ℕ) (hj:128 ≤ j):u.mem j=s.mem j:=by
    by_cases inside:∃a,128 ≤ a ∧ j=cell base bank a
    · obtain ⟨a,ha,rfl⟩:=inside
      exact (img.heap a ha).trans ((unchanged a ha).trans (orig.heap a ha).symm)
    · apply away _ ⟨by omega,?_⟩
      intro a ha eq;exact inside ⟨a,ha,eq⟩
  have ids:IDs base bank u.mem pts:=fun i hi=>(equal _ (high base (bank+1) (128+i))).trans (ready.2 i hi)
  have size:=hw pts.length (by simp [pointWords])
  have large:128<cap σ ∧ σ+1<cap σ:=by
    unfold cap
    have low:=Nat.pow_le_pow_left (by omega : 3≤σ+3) 8
    have hi:=Nat.pow_le_pow_right (by omega : 0<σ+3) (by decide : 1≤8)
    simp only [pow_one] at hi;omega
  have fits (i:ℕ) (eq:hit=some i):i<pts.length ∧ i+1<cap σ ∧ (point pts i).2.2<cap σ:=by
    have member:=sound i eq
    obtain ⟨_,p,hp,_⟩:=member
    have live: i<pts.length:=(List.getElem?_eq_some_iff.mp hp).choose
    have bd:=pointFit hw live
    exact ⟨live,by omega,by omega⟩
  obtain ⟨k,v,tail,kt,r57,vin,vout,keep⟩:=resolveRun base bank (cap σ) u hit pts img.baseReg img.bankReg
    ((img.reg 57 (by decide)).trans result) ids fits baseFit bankFit large.1
  have trace:BEval (cap σ) AnchorPlaneOperations.lookup s (n+k) v:=.seq exec tail
  have roomAll:AnchorPlaneOperations.lookup.room:=by decide
  obtain ⟨j,time,pc',state,inside,frame⟩:=native_command_link _ roomAll σ w wide s v _ trace P ω pc st entry code start
  have both (i:ℕ) (hi:128 ≤ i):v.mem i=s.mem i:=(keep i (by omega)).trans (equal i hi)
  have viewU:=liftLayout img rep
  have field (f l b j:ℕ):(localState base bank v).mem (addr f l b j)=(localState base bank u).mem (addr f l b j):=by
    have hi:=high base bank (addr f l b j)
    have ok:cell base bank (addr f l b j)≠57:=by omega
    simpa [localState,Nat.not_lt_of_ge (addrHi f l b j)] using keep _ ok
  have four:(localState base bank v).mem 4=(localState base bank u).mem 4:=keep _ (by decide)
  have repV:Layout (localState base bank v).mem pts active:=by simpa only [Layout,field,four] using viewU
  exact ⟨j,hit,v,time.trans (Nat.mul_le_mul_left _ (by omega)),pc',state,vin.trans (img.input.trans inp),
    vout.trans (img.output.trans out),⟨repV,fun i hi=>(both _ (high base (bank+1) (128+i))).trans (ready.2 i hi)⟩,
    r57,sound,empty,both,fun i hi=>(inside i hi).2.2,fun i hi=>(frame i hi).1⟩
