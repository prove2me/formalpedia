-- Prove2me | solution 1 for DynApproxIdx.Main.native_bind_separated_query_side_planes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:54:12.610275+00:00
-- url     : https://prove2.me/submissions/9a307ef3-c8fb-40b1-8f13-f4586b3f9375

import Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeBindBridgedQueryLayout DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.SignatureArena (emitFields pointer)
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (turn)
open DynApproxIdx.Main.FixedScaleQueryArena (work packets planes tempSide journal limit companion jobs directory widthPlane sourceA sourceB frame)

set_option maxHeartbeats 2400000
private theorem preserveReg (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]
private theorem fitReg {R j v : ℕ} {u : NatState} (idx : j<64) (fit : v<R) (atJ : u.mem j=v) :
    (reg j).small R u.mem := ⟨Or.inl idx,atJ.symm ▸ fit⟩
private theorem rowEmit {R dst : ℕ} (off : ℕ) (es : List Expr) (s : NatState)
    (floor : 128 ≤ dst) (space : dst+off+es.length < R) (cursor : s.mem 63=dst)
    (known : ∀e∈es,(e.small R s.mem) ∧ (∀m, (∀j,j < 64 → m j=s.mem j) → e.eval m=e.eval s.mem ∧ e.small R m)) :
    ∃d,BEval R (emitFields 63 off es) s es.length d ∧
      wordsAt d.mem (dst+off) (es.map (·.eval s.mem)) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j < dst+off ∨ dst+off+es.length ≤ j → d.mem j=s.mem j := by
  induction es generalizing off s with
  | nil => exact ⟨s,.skip _,(by simp [wordsAt]),rfl,rfl,fun _ _=>rfl⟩
  | cons e es ih =>
    let val:=e.eval s.mem
    let u:=s.put (dst+off) val
    have addr : (pointer 63 off).eval s.mem=dst+off := by change s.mem 63+off=_;rw [cursor]
    have addrFit : (pointer 63 off).small R s.mem := ⟨fitReg (by decide) (by omega) cursor,by change off < R;omega⟩
    have write : BEval R (.store (pointer 63 off) e) s 1 u := by
      change BEval R _ s 1 (s.put (dst+off) (e.eval s.mem))
      rw [←addr]
      exact .store addrFit (Or.inr (by rw [addr];omega)) (known _ (by simp)).1
    have regs (j : ℕ) (tiny : j < 64) : u.mem j=s.mem j := preserveReg _ _ _ j (by omega)
    have next (x : Expr) (h : x∈es) := (known x (List.mem_cons_of_mem _ h)).2 u.mem regs
    have vals : es.map (·.eval u.mem)=es.map (·.eval s.mem) := List.map_congr_left (fun x h=>(next x h).1)
    obtain ⟨d,tr,atVals,di,doo,frame⟩:=ih (off+1) u (by simp at space;omega) ((regs _ (by decide)).trans cursor)
      (fun x h=>⟨(next x h).2,fun m keep=>by rw [(next x h).1];exact (known x (List.mem_cons_of_mem _ h)).2 m (fun j lo=>(keep _ lo).trans (regs _ lo))⟩)
    have both : BEval R (emitFields 63 off (e::es)) s (1+es.length) d := .seq write tr
    refine ⟨d,by simpa only [List.length_cons,Nat.add_comm] using both,?_,di,doo,?_⟩
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,frame _ (Or.inl (by omega))];simp [u,NatState.put,val]
      | succ i =>
        rw [vals] at atVals
        have tail : i<(es.map (·.eval s.mem)).length := by simpa using hi
        have w := atVals i tail
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using w
    · intro j keep
      have offCell : j≠dst+off := by simp at keep;omega
      exact (frame _ (by simp at keep;omega)).trans (preserveReg _ _ _ j offCell)


private theorem regular {R i v : ℕ} {s : NatState} (j : i<64) (fit : v<R) (exactV : s.mem i=v) :
    (reg i).small R s.mem ∧
      (∀m, (∀j,j<64 → m j=s.mem j) → (reg i).eval m=(reg i).eval s.mem ∧ (reg i).small R m) := by
  refine ⟨fitReg j fit exactV,?_⟩
  intro m same
  have eq:=same i j
  exact ⟨eq,Or.inl j,(eq.trans exactV).symm ▸ fit⟩

private def Certified (R : ℕ) (s : NatState) (e : Expr) :=
  e.small R s.mem ∧
  ∀m,(∀j,j<64 → m j=s.mem j) → e.eval m=e.eval s.mem ∧ e.small R m
private theorem literalCert {R n : ℕ} {s : NatState} (h : n<R) : Certified R s (.lit n) :=
  ⟨h,fun _ _=>⟨rfl,h⟩⟩
private theorem smallConstant {R n : ℕ} {s : NatState} (large : 160<R) (h : n≤104) : Certified R s (.lit n) :=
  literalCert (by omega)
private theorem arithmeticCert {R : ℕ} {s : NatState} {op : RangeTree.RAM.Op} {a b : Expr}
    (l : Certified R s a) (r : Certified R s b) : Certified R s (.bin op a b) := by
  refine ⟨⟨l.1,r.1⟩,?_⟩
  intro m agree
  obtain ⟨eq₁,small₁⟩:=l.2 m agree
  obtain ⟨eq₂,small₂⟩:=r.2 m agree
  exact ⟨by simp only [Expr.eval,eq₁,eq₂],small₁,small₂⟩

private theorem carryCert {R : ℕ} {s u : NatState} {e : Expr}
    (cert : Certified R s e) (same : ∀j,j<64 → u.mem j=s.mem j) : Certified R u e := by
  obtain ⟨value,small⟩:=cert.2 u.mem same
  refine ⟨small,?_⟩
  intro m again
  obtain ⟨a,b⟩:=cert.2 m (fun j low=>(again j low).trans (same j low))
  exact ⟨a.trans value.symm,b⟩

theorem solution : NativeBindBridgedQueryLayout.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R U H N j bound mode s uLarge cap jBound fit boundFit frameAt controlsAt p
    have low : 128 ≤ frame U H := by unfold frame limit;omega
    have big : 160<R := by omega
    have limitUp : U ≤ limit U H := by unfold limit;omega
    have hUp : H ≤ limit U H := by
      have h : H ≤ NativePermanentEditLayout.start U H := by
        unfold NativePermanentEditLayout.start
        exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
      unfold limit NativePermanentEditLayout.inverse
      omega
    have nUp : N ≤ U := by
      have t := Nat.mul_le_mul_right N (by omega : 1 ≤ 16*(H+1))
      simp at t
      omega
    have limitFit : limit U H < R := by unfold frame at fit;omega
    have wordFit : ∀i∈[j,H,U,N,bound],i<R := by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨a,step1,aRegs,af,ai,ao,heapA⟩:=native_save_and_restore_errata_call_frame.2.1
      R (frame U H) 24 slots [j,H,U,N,bound] s low (by simp [slots];omega) frameAt rfl (by decide)
      (by decide) wordFit controlsAt
    have r20 : a.mem 20=j := aRegs 0 20 _ rfl rfl
    have r21 : a.mem 21=H := aRegs 1 21 _ rfl rfl
    have r22 : a.mem 22=U := aRegs 2 22 _ rfl rfl
    have r23 : a.mem 23=N := aRegs 3 23 _ rfl rfl
    have r24 : a.mem 24=bound := aRegs 4 24 _ rfl rfl
    have cLevel : Certified R a level := regular (by decide) (by omega) r20
    have cHeight : Certified R a height := regular (by decide) (by omega) r21
    have cUnit : Certified R a unit := regular (by decide) (by omega) r22
    have cNames : Certified R a names := regular (by decide) (by omega) r23
    have cDepth : Certified R a depth := regular (by decide) boundFit r24
    have cRound : Certified R a round := arithmeticCert cLevel (smallConstant big (by decide))
    have cInv : Certified R a inv := arithmeticCert
      (arithmeticCert (smallConstant big (by decide)) (arithmeticCert (smallConstant big (by decide)) cHeight)) cUnit
    have cCeiling : Certified R a ceiling := arithmeticCert cInv (arithmeticCert (smallConstant big (by decide)) cUnit)
    have cWork : Certified R a workExpr := arithmeticCert
      (arithmeticCert (smallConstant big (by decide)) cUnit) (arithmeticCert cLevel cNames)
    have cHigh : Certified R a highExpr := arithmeticCert
      (arithmeticCert (smallConstant big (by decide)) cCeiling) (arithmeticCert cLevel cNames)
    have cPackets : Certified R a packetExpr := arithmeticCert
      (arithmeticCert (smallConstant big (by decide)) cUnit) (arithmeticCert (arithmeticCert cHeight (smallConstant big (by decide))) cNames)
    have cPersistent : Certified R a persistent := arithmeticCert
      (arithmeticCert (smallConstant big (by decide)) cUnit) (arithmeticCert (arithmeticCert (smallConstant big (by decide)) cUnit) cRound)
    have cTemporary : Certified R a temporary := arithmeticCert
      (arithmeticCert cInv (arithmeticCert (smallConstant big (by decide)) cUnit))
      (arithmeticCert (arithmeticCert (smallConstant big (by decide)) cLevel) cNames)
    have cComp (m : NativeNumericFormation.Pass) : Certified R a (companionExpr m) := by
      cases m <;> exact arithmeticCert (smallConstant big (by decide)) cCeiling
    have cSource (m : NativeNumericFormation.Pass) : Certified R a (sourceExpr m) := by
      cases m <;> exact arithmeticCert (smallConstant big (by decide)) cCeiling
    have cEnd (m : NativeNumericFormation.Pass) : Certified R a (ownEnd m) := arithmeticCert (cSource m) cUnit
    have cJobs : Certified R a jobsExpr := arithmeticCert (smallConstant big (by decide)) cCeiling
    have cRow : Certified R a rowExpr := arithmeticCert
      (arithmeticCert (smallConstant big (by decide)) cCeiling) (arithmeticCert (smallConstant big (by decide))
        (arithmeticCert cLevel (smallConstant big (by decide))))
    have cWidth : Certified R a widthExpr := arithmeticCert (smallConstant big (by decide)) cCeiling
    have fieldA (e : Expr) (h : e∈controls mode) : Certified R a e := by
      simp only [controls,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact cHigh
      · exact cComp _
      · exact cDepth
      · exact cJobs
    have fieldB (e : Expr) (h : e∈sampler) : Certified R a e := by
      simp only [sampler,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
      · exact cPersistent
      · exact arithmeticCert cPersistent cUnit
      · exact cTemporary
      · exact arithmeticCert cTemporary cNames
      · exact cPackets
      · exact cWork
    have fieldC (e : Expr) (h : e∈relay mode) : Certified R a e := by
      simp only [relay,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact cRow
      · exact cEnd _
      · exact cWidth
      · exact cSource _
      · exact cEnd _
    obtain ⟨b,step2,stored1,bi,bo,heapB⟩:=rowEmit 0 (controls mode) a low (by simp [controls];omega) af fieldA
    have stableB (i : ℕ) (less : i < 64) : b.mem i=a.mem i := heapB _ (.inl (by omega))
    have bf : b.mem 63=frame U H := (stableB _ (by decide)).trans af
    obtain ⟨c,step3,stored2,ci,co,heapC⟩:=rowEmit 10 sampler b low (by simp [sampler];omega) bf
      (fun e h=>carryCert (fieldB e h) stableB)
    have stableC (i : ℕ) (less : i < 64) : c.mem i=a.mem i :=
      (heapC _ (.inl (by omega))).trans (stableB i less)
    have cf : c.mem 63=frame U H := (stableC _ (by decide)).trans af
    obtain ⟨v,step4,stored3,vi,vo,heapV⟩:=rowEmit 17 (relay mode) c low (by simp [relay];omega) cf
      (fun e h=>carryCert (fieldC e h) stableC)
    have stableV (i : ℕ) (less : i < 64) : v.mem i=a.mem i :=
      (heapV _ (.inl (by omega))).trans (stableC i less)
    have evalLim : ceiling.eval a.mem=limit U H := by
      change ((104+2*a.mem 21)*a.mem 22)+9*a.mem 22=_
      rw [r21,r22]
      unfold limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
      ring
    have evalSource (m : NativeNumericFormation.Pass) : (sourceExpr m).eval a.mem=buffers U H m := by
      cases m
      · change 76*ceiling.eval a.mem=76*limit U H;rw [evalLim]
      · change 78*ceiling.eval a.mem=78*limit U H;rw [evalLim]
    have evalEnd (m : NativeNumericFormation.Pass) : (ownEnd m).eval a.mem=rawEnd U H m := by
      change (sourceExpr m).eval a.mem+a.mem 22=_
      rw [evalSource,r22,rawEnd]
    have Aeq : (controls mode).map (·.eval a.mem)=[high U H N j,companion U H (turn mode),bound,jobs U H] := by
      change [71*ceiling.eval a.mem+a.mem 20*a.mem 23,(companionExpr (turn mode)).eval a.mem,a.mem 24,70*ceiling.eval a.mem]=_
      rw [r20,r23,r24,evalLim]
      cases mode <;> simp only [turn,companionExpr,companion,high,jobs,List.cons.injEq,true_and,and_true] <;> 
        first | exact congrArg (36*·) evalLim | exact congrArg (2*·) evalLim
    have Beq : sampler.map (·.eval a.mem)=[p.persistentSide,p.persistentFlag,p.querySide,p.queryFlag,packets U N H,work U N j] := by
      have invEq : inv.eval a.mem=NativePermanentEditLayout.inverse U H := by
        change (104+2*a.mem 21)*a.mem 22=_
        rw [r21,r22]
        unfold NativePermanentEditLayout.inverse NativePermanentEditLayout.start
        ring
      have per : persistent.eval a.mem=FixedScaleController.sidePlane U (j/2) := by
        change 70*a.mem 22+2*a.mem 22*(a.mem 20/2)=_
        rw [r20,r22]
        rfl
      have tmp : temporary.eval a.mem=tempSide U H N j := by
        change inv.eval a.mem+5*a.mem 22+2*a.mem 20*a.mem 23=_
        rw [r20,r22,r23,invEq]
        rfl
      change [persistent.eval a.mem,persistent.eval a.mem+a.mem 22,temporary.eval a.mem,temporary.eval a.mem+a.mem 23,
        69*a.mem 22+(a.mem 21+1)*a.mem 23,69*a.mem 22+a.mem 20*a.mem 23]=_
      rw [per,tmp,r20,r21,r22,r23]
      rfl
    have Ceq : (relay mode).map (·.eval a.mem)=[rowAt U H j,rawEnd U H mode,widthPlane U H,buffers U H (turn mode),rawEnd U H (turn mode)] := by
      change [72*ceiling.eval a.mem+5*(a.mem 20+1),(ownEnd mode).eval a.mem,74*ceiling.eval a.mem,
        (sourceExpr (turn mode)).eval a.mem,(ownEnd (turn mode)).eval a.mem]=_
      rw [evalLim,r20,evalEnd,evalEnd,evalSource]
      rfl
    have valB : (sampler.map (·.eval b.mem))=sampler.map (·.eval a.mem) :=
      List.map_congr_left (fun e h=>(fieldB e h).2 b.mem stableB |>.1)
    have valC : ((relay mode).map (·.eval c.mem))=(relay mode).map (·.eval a.mem) :=
      List.map_congr_left (fun e h=>(fieldC e h).2 c.mem stableC |>.1)
    have roomEnd : rawEnd U H mode<R := by
      cases mode <;> simp only [rawEnd,buffers,sourceA,sourceB]
      all_goals unfold frame at fit;omega
    let x:=v.put 59 (rawEnd U H mode)
    let d:=x.put 60 (rawEnd U H mode)
    have eEnd : (ownEnd mode).eval v.mem=rawEnd U H mode := ((cEnd mode).2 _ stableV).1.trans (evalEnd mode)
    have step5 : BEval R (.set 59 (ownEnd mode)) v 1 x := by
      change BEval R (.set 59 _) v 1 (v.put 59 (rawEnd U H mode))
      rw [←eEnd]
      exact .set (carryCert (cEnd mode) stableV).1
    have x59 : x.mem 59=rawEnd U H mode := by simp [x,NatState.put]
    have step6 : BEval R (.set 60 (reg 59)) x 1 d := by
      change BEval R (.set 60 _) x 1 (x.put 60 (rawEnd U H mode))
      rw [←show (reg 59).eval x.mem=rawEnd U H mode from x59]
      exact .set (fitReg (by decide) roomEnd x59)
    have stay (i : ℕ) (not59 : i≠59) (not60 : i≠60) : d.mem i=v.mem i :=
      (preserveReg _ _ _ _ not60).trans (preserveReg _ _ _ _ not59)
    rw [Aeq] at stored1
    rw [valB,Beq] at stored2
    rw [valC,Ceq] at stored3
    refine ⟨d,.seq step1 (.seq step2 (.seq step3 (.seq step4 (.seq step5 step6)))),?_,?_,?_,
      (preserveReg _ _ _ _ (by decide)).trans x59,by simp [d,NatState.put],
      vi.trans (ci.trans (bi.trans ai)),vo.trans (co.trans (bo.trans ao)),?_⟩
    · intro i hi
      have h := stored1 i hi
      rw [stay _ (by omega) (by omega),heapV _ (.inl (by simp at hi;omega)),heapC _ (.inl (by simp at hi;omega))]
      simpa using h
    · intro i hi
      rw [stay _ (by omega) (by omega),heapV _ (.inl (by simp at hi;omega))]
      exact stored2 i hi
    · intro i hi
      rw [stay _ (by omega) (by omega)]
      exact stored3 i hi
    · intro i miss untouched
      have notSlots : i∉slots := fun h=>miss (List.mem_append_left _ h)
      have n59 : i≠59 := by intro eq;exact miss (by simp [writtenRegs,eq])
      have n60 : i≠60 := by intro eq;exact miss (by simp [writtenRegs,eq])
      have f := frame U H
      unfold writes at untouched
      simp only [controls,sampler,relay,List.length_cons,List.length_nil] at heapB heapC heapV
      exact (stay i n59 n60).trans ((heapV i (by omega)).trans
        ((heapC i (by omega)).trans ((heapB i (by omega)).trans (heapA i notSlots))))
  · intro mode
    cases mode <;> dsimp [program,controls,sampler,relay,slots,level,height,unit,names,depth,NativeBindBridgedQueryLayout.round,inv,ceiling,
      workExpr,highExpr,packetExpr,persistent,temporary,companionExpr,sourceExpr,ownEnd,jobsExpr,rowExpr,widthExpr,turn,
      NativeErrataCallFrame.restore,NativeErrataCallFrame.address,emitFields,pointer,Cmd.room,Expr.need] <;> decide
  · intro U H N j uLarge cap jBound
    have low : (H+1)*N ≤ U := by nlinarith
    have nCap : N ≤ (H+1)*N := by simpa using Nat.mul_le_mul_right N (by omega : 1 ≤ H+1)
    have qCap : (j+1)*N ≤ (H+1)*N := Nat.mul_le_mul_right N (by omega)
    have uCap : U ≤ limit U H := by unfold limit;omega
    have packetsBelow : packets U N H+3*N ≤ 70*U := by
      unfold packets work
      calc
        _ ≤ 69*U+16*((H+1)*N) := by omega
        _ ≤ _ := by convert Nat.add_le_add_left cap (69*U) using 1 <;> ring
    have bound : j*N+N ≤ U := by
      exact (by simpa [Nat.add_mul] using qCap : j*N+N ≤ (H+1)*N).trans low
    simp only [jobs,high,directory]
    omega
