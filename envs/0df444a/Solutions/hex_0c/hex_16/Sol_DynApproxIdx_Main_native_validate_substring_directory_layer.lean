-- Prove2me | solution 1 for DynApproxIdx.Main.native_validate_substring_directory_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:51:06.558948+00:00
-- url     : https://prove2.me/submissions/64adf244-9cdc-40f9-9588-29bbed031661

import Definitions.hex_15.hex_00.Def_DynApproxIdx_Main_NativeFringePreflight
open DynApproxIdx.Main NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SignatureArena OrderedNameTable RangeTree.RAM
open NativeFringePreflight NativeFringeDirectoryWalk NativeFringeLayerController NativeFringeLayerWidthStep NativeSubstringArmExecution
open NativeSubstringPassInput NativeFragmentEndpoint NativeContextRead NativeParseInfo SubstringFringeView
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace LayerControllerArena
theorem monotonePlaced {B R top top' m m' p} (a : Bin) (ok : placed B R top m p a)
    (later : top≤top') (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : placed B R top' m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,hi,row,rest⟩ := ok
    refine ⟨lo,by omega,?_,rest⟩
    intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    refine ⟨lo,by omega,?_,?_,?_⟩
    · intro i;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),row i]
    · rw [same (p+5) (by omega) (by omega)];exact ia ha
    · rw [same (p+6) (by omega) (by omega)];exact ib hb
theorem before {B R top m p} (t : Bin) (h : placed B R top m p t) : 128 ≤ p ∧ p+13 ≤ top := by
  cases t <;> exact ⟨h.1,h.2.1⟩
end LayerControllerArena
private theorem optTransport {B R top later} (x : Table) (s d : NatState) (r v : ℕ) (p : optionPlaced B R top s r x)
    (le : top≤later) (mem : d.mem v=s.mem r) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d v x := by
  cases x with
  | none => exact mem.trans p
  | some t => change placed _ _ _ _ (d.mem v) _;rw [mem];exact LayerControllerArena.monotonePlaced _ p le heap
private theorem arrChange {m m' : ℕ → ℕ} {p a} (at' : wordsAt m p a) (same : ∀j,p≤j → j<p+a.length → m' j=m j) : wordsAt m' p a := by
  intro i hi;exact (same (p+i) (by omega) (by omega)).trans (at' i hi)


private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128 ≤ j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2

private theorem keep (s : NatState) (p x i : ℕ) (h:i≠p) : (s.put p x).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne h]

private theorem movedReady {R : ℕ} (a : Invocation) (s d : NatState) (h : DataReady a R s)
    (eq : ∀i,128 ≤ i → d.mem i=s.mem i) (h63 : d.mem 63=s.mem 63) : DataReady a R d := by
  obtain ⟨good,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,ptr,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,bits,fit⟩:=h
  have dt:=optTransport _ (s.put 50 root) (d.put 50 root) 50 50 tree le_rfl (by simp [NatState.put])
    (fun i near _=>by rw [keep _ _ _ _ (by omega),keep _ _ _ _ (by omega),eq _ near])
  have hword:=arrChange hw (m':=d.mem) (fun i near far=>eq i (by omega))
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=good
  have mov (xs : List ℕ) (p : ℕ) (h : Handles s.mem p xs) (pb : 128 ≤ p) : Handles d.mem p xs := by
    induction xs generalizing p with
    | nil=>trivial
    | cons x xs ih=>exact ⟨(eq (p+5) (by omega)).trans h.1,ih _ h.2 (by omega)⟩
  have tables (p : Packet) (hit:p∈a.job.plan.items) := And.intro
    ((eq (a.job.plan.widthBase+p.1) (by omega)).trans (plane p hit).1)
    ((eq (a.job.plan.sideBase+p.1) (by omega)).trans (plane p hit).2)
  exact ⟨⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩,safe,bf,big,cnt,small,raw,ncap,topLow,hl,hc,il,ic,sep,heap,scratch,cap,
    h63.trans ptr,⟨root,hword,dt⟩,lp,rp,la,rb,lr,rr,le,re,mov _ _ lh leftLow,mov _ _ rh rightLow,tables,model,widths,bits,fit⟩

private theorem updateEq {C : Context} {a : NativeFringeDirectory.Row} {s d : NatState} {p l nl q nr first stop : ℕ}
    (prep : NativeFringeDirectory.Prepared d p C.header C.stop C.out a l nl q nr first stop)
    (fr : SetupFrame C s d) : ∀i,128 ≤ i → d.mem i=(updated C a s).mem i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,side,dst,last⟩:=prep
  intro i low
  by_cases a1:i=C.header+1
  · subst i;simpa [updated,NatState.put,Function.update_of_ne (by omega : C.header+1≠C.header+5),Function.update_of_ne (by omega : C.header+1≠C.header+6)] using side
  by_cases a5:i=C.header+5
  · subst i;simpa [updated,NatState.put,Function.update_of_ne (by omega : C.header+5≠C.header+6)] using dst
  by_cases a6:i=C.header+6
  · subst i;simpa [updated,NatState.put] using last
  simp only [updated,NatState.put,Function.update_of_ne a1,Function.update_of_ne a5,Function.update_of_ne a6]
  exact fr _ (by simp [NativeFringeDirectory.changed,NativeFringeDirectory.loads];omega) a1 a5 a6

private theorem mapAll {P Q : Invocation→Prop} (w : Work) (h:w.all P) (f:∀a,P a→Q a) : w.all Q := by
  cases w with | one a=>exact f _ h | two b=>exact ⟨f _ h.1,f _ h.2⟩

theorem solution : NativeFringePreflight.Spec := by
  intro R C p a j s d plan prep frame
  have same := updateEq prep frame
  obtain ⟨low,ptr,⟨qlo,qout,oc⟩,⟨lp,rp,nl,nr⟩,⟨ordered,ends⟩,row,output,header,front,hm,room,ins,al,widths,wbLo,ht,wc,wb,spell⟩:=plan
  obtain ⟨_,r63,_,_,p16,p17,p18,p19,p20,p45,p50,p36,p37,p44,p46,_,_,_⟩:=prep
  injection row with c tail
  injection tail with q tail
  injection tail with root len
  have virt63 : (updated C a s).mem 63=s.mem 63 := by
    simp [updated,NatState.put,Function.update_of_ne (by omega : 63≠C.header+1),Function.update_of_ne (by omega : 63≠C.header+5),Function.update_of_ne (by omega : 63≠C.header+6)]
  have ready63 := r63.trans (virt63.trans ptr).symm
  have newJobs := by
    have H (b : Invocation) (h : DataReady b R (updated C a s) ∧ b.job.last≤j.q ∧ (b.header+11≤j.q ∨ j.out+19≤b.header) ∧
        b.name=j.name ∧ b.job.mode=kind j.step ∧ NativeSubstringCompression.op b.job.mode b.partition=j.step) :=
      And.intro (movedReady b _ _ h.1 same ready63) h.2
    exact mapAll j.work al H
  have frontier : Frontier R j.C j.q j.step j.decode j.name d.mem j.root j.tree := by
    cases val:j.tree with
    | none => trivial
    | some tree => rw [val] at front;exact ⟨treeFrame tree front.1 (fun i near _=>same i near),front.2⟩
  refine ⟨⟨qlo,qout,oc,lp,rp,nl,nr,ordered,ends,p16,p17,p18,p19,p20.trans output,
    p36.trans c,p37.trans q,p44.trans root,p45,p50,p46.trans len,frontier,hm,room,ins,newJobs⟩,?_,wbLo,ht,wc,?_,spell⟩
  · intro i x hit;exact (same (C.width+i) (by omega)).trans (widths i x hit)
  · rw [←header]
    exact (frame _ (by simp [NativeFringeDirectory.changed,NativeFringeDirectory.loads];omega) (by omega) (by omega) (by omega)).trans wb
