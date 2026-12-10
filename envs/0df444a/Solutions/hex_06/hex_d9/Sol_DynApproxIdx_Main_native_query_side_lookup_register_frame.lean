-- Prove2me | solution 1 for DynApproxIdx.Main.native_query_side_lookup_register_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T15:17:45.073487+00:00
-- url     : https://prove2.me/submissions/384ab27c-7020-403f-84b1-a2b2a6bb7339

import Definitions.hex_f8.hex_84.Def_DynApproxIdx_Main_StableTemporarySideJournal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_bd.hex_58.Thm_DynApproxIdx_Main_native_lazy_recompression_side
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.TemporarySideJournal
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem plusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem loadV {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v : s.mem (e.eval s.mem)=x := addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem storeV {R x j : ℕ} {s : NatState} {a e : Expr} (addr : V R s a j) (high : 128 ≤ j) (v : V R s e x) :
    BEval R (.store a e) s 1 (s.put j x) := by
  have ev : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (Or.inr (addr.2 ▸ high)) v.1
  rwa [addr.2,v.2] at ev

private def Cleared (base : ℕ) (xs : List ℕ) (s d : NatState) := d.input=s.input ∧ d.output=s.output ∧ d.mem 60=base ∧
  ∀j,j≠60 → (cleanFoot base xs j → d.mem j=0) ∧ (¬cleanFoot base xs j → d.mem j=s.mem j)

private theorem clearing (base R : ℕ) (xs : List ℕ) (s : NatState) (floor : 128 ≤ base) (room : base+xs.length<R)
    (end_ : s.mem 60=base+xs.length) (start : s.mem 61=base) (data : logAt base xs s.mem) (legal : allowed R base xs) :
    ∃ d,BEval R clear s (4*xs.length+1) d ∧ Cleared base xs s d := by
  induction xs using List.reverseRecOn generalizing s with
  | nil=>
    simp only [List.length_nil,Nat.add_zero] at room end_
    refine ⟨s,.stop ⟨(regV _ _ _ (by decide) room start).1,(regV _ _ _ (by decide) room end_).1⟩ (by change s.mem 60 ≤ s.mem 61;omega),rfl,rfl,end_,?_⟩
    intro j neq;exact ⟨by simp [cleanFoot],fun _=>rfl⟩
  | append_singleton ys a ih=>
    let ix:=base+ys.length
    have length : (ys++[a]).length=ys.length+1:=by simp
    rw [length] at room end_
    have last : s.mem ix=a := by simpa [ix] using data ys.length (by simp)
    obtain ⟨ahi,afit,away⟩:=legal a (by simp)
    rw [length] at away
    have diff : a≠ix := by dsimp [ix];omega
    let u:=s.put 60 ix
    let v:=u.put a 0
    let f:=v.put ix 0
    have pointer : u.mem 60=ix := by simp [u,NatState.put]
    have atIx : u.mem ix=a := (keep s _ _ _ (by dsimp [ix];omega)).trans last
    have bp:=regV (R:=R) u 60 ix (by decide) (by dsimp [ix];omega) pointer
    have iv : v.mem 60=ix := (keep u _ _ _ (by omega)).trans pointer
    have decrement : V R s (reg 60-1) ix :=
      ⟨⟨(regV _ _ _ (by decide) room end_).1,by change 1<R;omega⟩,by change s.mem 60-1=base+ys.length;omega⟩
    have one : BEval R pop s 3 f := .seq (setV decrement) (.seq (storeV (loadV bp (by dsimp [ix];omega) afit atIx) ahi (litV _ 0 (by omega)))
      (storeV (regV _ _ _ (by decide) (by dsimp [ix];omega) iv) (by dsimp [ix];omega) (litV _ 0 (by omega))))
    have same {j : ℕ} (r : j≠60) (a' : j≠a) (i' : j≠ix) : f.mem j=s.mem j :=
      (keep v _ _ _ i').trans ((keep u _ _ _ a').trans (keep s _ _ _ r))
    have clearedA : f.mem a=0 := by simp [f,v,NatState.put,Function.update_of_ne diff]
    have clearedI : f.mem ix=0 := by simp [f,NatState.put]
    have nextEnd : f.mem 60=ix := (keep v _ _ _ (by dsimp [ix];omega)).trans iv
    have short : logAt base ys f.mem := by
      intro j hj
      rw [same (by omega) (by omega) (by dsimp [ix];omega)]
      exact (data j (by simp;omega)).trans (List.getElem_append_left hj)
    have allowed' : allowed R base ys := by
      intro j hj;obtain ⟨z,up,gap⟩:=legal j (by simp [hj]);rw [length] at gap;exact ⟨z,up,by omega⟩
    obtain ⟨d,tail_,di,doo,final_,frame⟩:=ih f (by omega) nextEnd ((same (by decide) (by omega) (by dsimp [ix];omega)).trans start) short allowed'
    have run_ : BEval R clear s (1+3+(4*ys.length+1)) d := .more ⟨(regV _ _ _ (by decide) (by omega) start).1,(regV _ _ _ (by decide) room end_).1⟩
      (by change s.mem 61 < s.mem 60;omega) one tail_
    refine ⟨d,by simpa only [clear,length,show 4*(ys.length+1)+1=1+3+(4*ys.length+1) by omega] using run_,di,doo,final_,?_⟩
    intro j ne
    have localEq : cleanFoot base (ys++[a]) j ↔ cleanFoot base ys j ∨ j=a ∨ j=ix := by
      unfold cleanFoot ix;simp only [List.mem_append,List.mem_singleton,length];
      by_cases was : j∈ys <;>by_cases eq : j=a <;>simp only [was,eq,true_or,or_true,false_or,or_false] <;>omega
    obtain ⟨cl,fr⟩:=frame j ne
    constructor
    · intro hit
      by_cases was : cleanFoot base ys j
      · exact cl was
      · rw [fr was];rcases localEq.mp hit with h|rfl|rfl
        · exact False.elim (was h)
        · exact clearedA
        · exact clearedI
    · intro no
      have avoid:=mt localEq.mpr no
      exact (fr (fun h=>avoid (.inl h))).trans (same ne (fun h=>avoid (.inr (.inl h))) (fun h=>avoid (.inr (.inr h))))

private theorem choose (R high low x y : ℕ) (s : NatState) (regs : high<64 ∧ low<64 ∧ low≠46)
    (bounds : x<R ∧ y<R) (reads : s.mem high=x ∧ s.mem low=y) :
    BEval R (choosePair high low) s 2 ((s.put 46 x).put 47 y) :=
  .seq (setV (regV _ _ _ regs.1 bounds.1 reads.1)) (setV (regV _ _ _ regs.2.1 bounds.2 ((keep _ _ _ _ regs.2.2).trans reads.2)))

private theorem appendLog (R ts tf id top : ℕ) (s : NatState)
    (safe : 128 ≤ top ∧ top+2<R ∧ ts+id<R ∧ tf+id<R)
    (r42 : s.mem 42=ts) (r43 : s.mem 43=tf) (r55 : s.mem 55=id) (r60 : s.mem 60=top) :
    ∃ d,BEval R appendPair s 3 d ∧ d.input=s.input ∧ d.output=s.output ∧ d.mem 60=top+2 ∧
      logAt top [ts+id,tf+id] d.mem ∧ ∀j,j≠60 → (j<top ∨ top+2 ≤ j) → d.mem j=s.mem j := by
  obtain ⟨fl,limit,as,af⟩:=safe
  let u:=s.put top (ts+id)
  let v:=u.put (top+1) (tf+id)
  let d:=v.put 60 (top+2)
  have raw (j : ℕ) (low : j<64) : v.mem j=s.mem j := (keep u _ _ _ (by omega)).trans (keep s _ _ _ (by omega))
  have p:=regV (R:=R) s 60 top (by decide) (by omega) r60
  have one : BEval R (.store (reg 60) (reg 42+reg 55)) s 1 u :=
    storeV p fl (plusV (regV _ _ _ (by decide) (by omega) r42) (regV _ _ _ (by decide) (by omega) r55))
  have up:=regV (R:=R) u 60 top (by decide) (by omega) ((keep s _ _ _ (by omega)).trans r60)
  have step : BEval R (.store (reg 60+1) (reg 43+reg 55)) u 1 v :=
    storeV (plusV up (litV _ 1 (by omega))) (by omega)
      (plusV (regV _ _ _ (by decide) (by omega) ((keep s _ _ _ (by omega)).trans r43))
        (regV _ _ _ (by decide) (by omega) ((keep s _ _ _ (by omega)).trans r55)))
  have final_ : BEval R (.set 60 (reg 60+2)) v 1 d :=
    setV (plusV (regV _ _ _ (by decide) (by omega) ((raw 60 (by decide)).trans r60)) (litV _ 2 (by omega)))
  refine ⟨d,.seq one (.seq step final_),rfl,rfl,by simp [d,NatState.put],?_,?_⟩
  · intro j hj
    change j<2 at hj
    interval_cases j
    · simpa [d,v,u,NatState.put,Function.update_of_ne (by omega : top≠60)]
    · simpa [d,v,NatState.put,Function.update_of_ne (by omega : top+1≠60)]
  · intro j ne outside
    exact (keep v _ _ _ ne).trans ((keep u _ _ _ (by omega)).trans (keep s _ _ _ (by omega)))

private theorem routing (R N base id top : ℕ) (p : Planes) (hp ht : Bool) (s : NatState) (layout : Layout R N base p)
    (fit : id<N) (floor : base ≤ top) (room : top+2<R) (input : inputs p id top s.mem)
    (pbit : s.mem (p.persistentFlag+id)=bit hp) (tbit : s.mem (p.queryFlag+id)=bit ht) :
    ∃ k d,k ≤ 7 ∧ BEval R route s k d ∧ routed p top id hp ht s d := by
  obtain ⟨lo,p1,p2,p3,p4,bR⟩:=layout
  obtain ⟨r40,r41,r42,r43,r55,r60⟩:=input
  have pin:=plusV (regV (R:=R) s 41 _ (by decide) (by omega) r41) (regV _ _ _ (by decide) (by omega) r55)
  have smallBit (b : Bool) : bit b<R := by cases b <;>unfold bit <;>simp <;>omega
  have gate : V R s (flag 41) (bit hp) := loadV pin (by omega) (smallBit hp) pbit
  have cond : (0:Expr).small R s.mem ∧ (flag 41).small R s.mem := ⟨by change 0<R;omega,gate.1⟩
  cases hp with
  | true=>
    let u:=(s.put 46 p.persistentSide).put 47 p.persistentFlag
    have act:=choose R 40 41 _ _ s ⟨by decide,by decide,by decide⟩ ⟨by omega,by omega⟩ ⟨r40,r41⟩
    refine ⟨3,u,by decide,.yes cond (by rw [gate.2];change 0<1;decide) act,rfl,rfl,?_,?_,?_,?_,?_⟩
    · simp [selected,u,NatState.put]
    · simp [selected,u,NatState.put]
    · simpa [extra,u,NatState.put] using r60
    · simp [extra,logAt]
    · intro j n0 n1 _ _;exact (keep _ _ _ _ n1).trans (keep _ _ _ _ n0)
  | false=>
    let u:=(s.put 46 p.querySide).put 47 p.queryFlag
    have copy:=choose R 42 43 _ _ s ⟨by decide,by decide,by decide⟩ ⟨by omega,by omega⟩ ⟨r42,r43⟩
    have unchanged (j : ℕ) (a : j≠46) (b : j≠47) : u.mem j=s.mem j := (keep _ _ _ _ b).trans (keep _ _ _ _ a)
    have tmp:=plusV (regV (R:=R) u 43 _ (by decide) (by omega) ((unchanged _ (by decide) (by decide)).trans r43))
      (regV _ _ _ (by decide) (by omega) ((unchanged _ (by decide) (by decide)).trans r55))
    have flag_ : V R u (flag 43) (bit ht) := loadV tmp (by omega) (smallBit ht) ((unchanged _ (by omega) (by omega)).trans tbit)
    have next : (0:Expr).small R u.mem ∧ (flag 43).small R u.mem := ⟨by change 0<R;omega,flag_.1⟩
    have miss : (flag 41).eval s.mem ≤ (0:Expr).eval s.mem := by rw [gate.2];rfl
    cases ht with
    | true=>
      refine ⟨4,u,by decide,.no cond miss (.seq copy (.yes next (by rw [flag_.2];change 0<1;decide) (.skip _))),rfl,rfl,?_,?_,?_,?_,?_⟩
      · simp [selected,u,NatState.put]
      · simp [selected,u,NatState.put]
      · simpa [extra,u,NatState.put] using r60
      · simp [extra,logAt]
      · intro j a b _ _;exact unchanged j a b
    | false=>
      obtain ⟨d,wrote,di,doo,top',log_,frame⟩:=appendLog R p.querySide p.queryFlag id top u ⟨by omega,room,by omega,by omega⟩
        ((unchanged _ (by decide) (by decide)).trans r42) ((unchanged _ (by decide) (by decide)).trans r43)
        ((unchanged _ (by decide) (by decide)).trans r55) ((unchanged _ (by decide) (by decide)).trans r60)
      refine ⟨7,d,by decide,.no cond miss (.seq copy (.no next (by rw [flag_.2];rfl) wrote)),di,doo,?_,?_,top',log_,?_⟩
      · rw [frame _ (by decide) (.inl (by omega))];simp [selected,u,NatState.put]
      · rw [frame _ (by decide) (.inl (by omega))];simp [selected,u,NatState.put]
      · intro j a b c safe;exact (frame _ c safe).trans (unchanged j a b)

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem roomRoute : route.room := by norm_num [route,flag,choosePair,appendPair,Cmd.room,Expr.need]
private theorem roomClear : clear.room := by norm_num [clear,pop,Cmd.room,Expr.need] <;> decide
private theorem clearMachine : CleanupSpec := by
  intro σ w base xs P ω pc c wide floor size here entry r60 r61 data legal
  obtain ⟨d,run_,di,doo,reset,all⟩:=clearing base (cap σ) xs (observe c) floor size r60 r61 data legal
  obtain ⟨k,cost,endpc,match_,middle,peak⟩:=native_command_link clear roomClear σ w wide (observe c) d _ run_ P ω pc c entry here ⟨fun _ _=>rfl,rfl,rfl⟩
  refine ⟨k,cost,endpc,(match_.mem _ (.inl (by decide))).trans reset,match_.input.trans di,match_.output.trans doo,?_,fun j z=>(middle j z).2.2,peak⟩
  intro j hj;have same:=match_.mem j (.inr hj)
  have f:=all j (by omega)
  exact ⟨fun ok=>BitVec.eq_of_toNat_eq (same.trans (f.1 ok)),fun ok=>BitVec.eq_of_toNat_eq (same.trans (f.2 ok))⟩
open NativeLazyParseSide (Cache chosen draws ticks word cached cell touched)
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem flagNat {w : ℕ} (width : 0<w) {s f : ℕ} {m : ℕ→BitVec w} (k : Option Bool) (h : cell m s f k) :
    (m f).toNat=bit k.isSome := by
  cases k with
  | none=>rw [show m f=0 from h];rfl
  | some b=>rw [h.1];simp [bit,BitVec.toNat_one,width]
private theorem guarded (s f j : ℕ) (g : Option Bool) (hj : 128 ≤ j) (avoid : g=none → j≠s ∧ j≠f) : j∉touched s f g := by
  have sm : ∀j∈NativeLazyParseSide.scratch,j<64 := by decide
  have no : j∉NativeLazyParseSide.scratch := fun h=>by have :=sm _ h;omega
  cases g with
  | some _=>exact no
  | none=>simpa only [touched,Finset.mem_insert,not_or] using ⟨(avoid rfl).1,(avoid rfl).2,no⟩
private theorem lookMachine : StableLookupSpec := by
  intro σ w N base id top pc p perm temp P ω c pos wide capBound layout iok floor room here entry inputs_ per tmp
  let a:=perm id; let t:=temp id
  let pr:=a.or t
  let add:=extra p id a.isSome t.isSome
  let S:=selected a.isSome p.persistentSide p.querySide
  let F:=selected a.isSome p.persistentFlag p.queryFlag
  let bank:=if a.isSome then perm else temp
  have bankAt : bank id=pr := by cases h:perm id <;>simp [a,t,pr,h,bank]
  have selectedSpace : 128 ≤ S ∧ S+N ≤ F ∧ F+N ≤ base := by
    obtain ⟨h0,h1,h2,h3,h4,_⟩:=layout
    cases h:a <;>simp [S,F,selected,h] <;>omega
  obtain ⟨startSide,sep,endFlag⟩:=selectedSpace
  obtain ⟨lo,p1,p2,p3,p4,bR⟩:=layout
  have prep:=routing (cap σ) N base id top p a.isSome t.isSome (observe c) ⟨lo,p1,p2,p3,p4,bR⟩ iok floor room inputs_
    (flagNat pos _ (per id iok)) (flagNat pos _ (tmp id iok))
  obtain ⟨k,v,small,ev,vi,vo,ss,ff,ptr,packed,agree⟩:=prep
  have right:=rightAt (A:=route.emit.code pc) (B:=NativeLazyParseSide.code (pc+route.emit.size)) here
  rw [blen] at right
  obtain ⟨n,nt,point,link,middle,peak⟩:=native_command_link route roomRoute σ w wide (observe c) v k ev P ω pc c entry
    (leftAt (B:=NativeLazyParseSide.code (pc+route.emit.size)) here) ⟨fun _ _=>rfl,rfl,rfl⟩
  let u:=run P ω c n
  have linkM (j : ℕ) (out : Outside 64 j) : (u.mem j).toNat=v.mem j := link.mem j out
  have frameU (j : ℕ) (low : 128 ≤ j) (gap : j<top ∨ top+add.length ≤ j) : u.mem j=c.mem j :=
    BitVec.eq_of_toNat_eq ((linkM j (.inr low)).trans (agree j (by omega) (by omega) (by omega) gap))
  have inBank (j : ℕ) (ok : j<N) : cell u.mem (S+j) (F+j) (bank j) := by
    apply copyCell _ (frameU _ (by omega) (.inl (by omega))) (frameU _ (by omega) (.inl (by omega)))
    cases h:a <;>simpa [S,F,bank,selected,h] using (by first | exact tmp j ok | exact per j ok)
  have r55 : (u.mem 55).toNat=id := (linkM _ (.inl (by decide))).trans ((agree 55 (by decide) (by decide) (by decide) (.inl (by omega))).trans inputs_.2.2.2.2.1)
  have seed : u.coinPos=c.coinPos := (peak n le_rfl).1
  have read:=native_lazy_recompression_side.1 w (pc+route.emit.size) S F N id bank P ω u pos startSide sep (endFlag.trans capBound) iok right point
    ((linkM _ (.inl (by decide))).trans ss) ((linkM _ (.inl (by decide))).trans ff) r55 inBank
  rw [bankAt,seed] at read
  let m:=ticks pr
  let d:=run P ω u m
  let val:=chosen pr (ω c.coinPos)
  obtain ⟨dpc,answer,draw,cache_,frames,alive⟩:=read
  have endFrame:=frames m (by rfl)
  have memD {j : ℕ} (avoid : j∉touched (S+id) (F+id) pr) : d.mem j=u.mem j := endFrame.2.2.2.2.1 j avoid
  have hitBound : m ≤ 10 := by change ticks pr ≤ 10;cases pr <;>simp [ticks]
  have kept (j : ℕ) (hi : 128 ≤ j) (range : j<top ∨ top+add.length ≤ j) (skip : j∉add) : d.mem j=c.mem j := by
    apply Eq.trans (memD (guarded _ _ _ _ hi ?_)) (frameU _ hi range)
    intro missing
    cases h:a <;>cases z:t <;>simp [pr,h,z] at missing
    simpa [add,S,F,extra,selected,h,z] using skip
  have sameP : cached d.mem p.persistentSide p.persistentFlag N perm := by
    intro j hj
    apply copyCell _ _ _ (per j hj)
    · apply kept _ (by omega) (.inl (by omega));cases a <;>cases t <;>simp [add,extra] <;>omega
    · apply kept _ (by omega) (.inl (by omega));cases a <;>cases t <;>simp [add,extra] <;>omega
  have sameQ : cached d.mem p.querySide p.queryFlag N (if a.isSome then temp else Function.update temp id (some val)) := by
    cases ha:a with
    | none=>simpa [S,F,bank,selected,ha,val] using cache_
    | some b=>
      simp only [ha,Option.isSome_some,↓reduceIte]
      intro j hj
      apply copyCell _ _ _ (tmp j hj)
      · exact kept _ (by omega) (.inl (by omega)) (by simp [add,extra,ha])
      · exact kept _ (by omega) (.inl (by omega)) (by simp [add,extra,ha])
  have logD : logAt top add (observe d).mem := by
    intro j hj
    have unchanged : d.mem (top+j)=u.mem (top+j) := memD (guarded _ _ _ _ (by omega) (fun _=>by constructor <;>omega))
    exact (congrArg BitVec.toNat unchanged).trans ((linkM _ (.inr (by omega))).trans (packed j hj))
  have r60 : (d.mem 60).toNat=top+add.length := by
    have no : 60∉touched (S+id) (F+id) pr := by cases pr <;>simp [touched,NativeLazyParseSide.scratch] <;>omega
    exact (congrArg BitVec.toNat (memD no)).trans ((linkM _ (.inl (by decide))).trans ptr)
  have total : run P ω c (n+m)=d := splitTime P ω c n m
  refine ⟨n+m,by have := Nat.mul_le_mul_left (route.emit.size+2) small;omega,?_⟩
  dsimp only
  rw [total]
  refine ⟨dpc,answer,draw,sameP,sameQ,r60,logD,endFrame.1.trans (link.input.trans vi),endFrame.2.1.trans (link.output.trans vo),kept,?_,?_,?_⟩
  · intro j lo unused
    obtain ⟨routeScratch,lazyScratch⟩:=Finset.notMem_union.mp unused
    have ns : j∉touched (S+id) (F+id) pr := by
      cases pr with
      | some b=>exact lazyScratch
      | none=>simpa only [touched,Finset.mem_insert,not_or] using
        (show j≠S+id ∧ j≠F+id ∧ j∉NativeLazyParseSide.scratch from ⟨by omega,by omega,lazyScratch⟩)
    have h46 : j≠46 := fun h=>routeScratch (by rw [h];decide)
    have h47 : j≠47 := fun h=>routeScratch (by rw [h];decide)
    have h60 : j≠60 := fun h=>routeScratch (by rw [h];decide)
    exact (memD ns).trans (BitVec.eq_of_toNat_eq ((linkM j (.inl lo)).trans (agree j h46 h47 h60 (.inl (by omega)))))
  · intro j hj
    by_cases small : j<n
    · exact (middle _ small).2.2
    · have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq];exact (alive _ (by omega)).2.2
  · intro j hj
    by_cases small : j ≤ n
    · have castJ : (j:ℕ∞) ≤ (↑(n+m):ℕ∞) := by exact_mod_cast hj
      exact ((peak _ small).2.trans (add_le_add_right castJ _)).trans (by exact le_self_add)
    · have eq : run P ω c j=run P ω u (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq];have q:=(frames (j-n) (by omega)).2.2.2.2.2.2
      have count : (touched (S+id) (F+id) pr).card ≤ 7 := by
        cases pr with
        | some b=>exact (by decide : NativeLazyParseSide.scratch.card ≤ 7)
        | none=>
          have x:=Finset.card_insert_le (S+id) (insert (F+id) NativeLazyParseSide.scratch)
          have y:=Finset.card_insert_le (F+id) NativeLazyParseSide.scratch
          have z : NativeLazyParseSide.scratch.card=5 := by decide
          change (insert _ (insert _ NativeLazyParseSide.scratch)).card ≤ 7;omega
      calc
        _ ≤ usedCells u+(touched (S+id) (F+id) pr).card := q
        _ ≤ usedCells c+n+7 := by gcongr;exact (peak _ le_rfl).2;exact_mod_cast count
        _ ≤ _ := by
          have castN : (n:ℕ∞) ≤ (↑(n+m):ℕ∞) := by exact_mod_cast (show n ≤ n+m by omega)
          exact add_le_add_left (add_le_add_right castN _) _

theorem solution : StableLookupSpec := by exact lookMachine
