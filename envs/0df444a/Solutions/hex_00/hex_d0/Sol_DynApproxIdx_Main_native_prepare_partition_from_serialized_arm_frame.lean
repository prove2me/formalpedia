-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_partition_from_serialized_arm_frame
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:48:37.328328+00:00
-- url     : https://prove2.me/submissions/8f1154c4-b1ab-4902-b2a6-b287d7a9abcb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_3a.hex_c8.Def_DynApproxIdx_Main_NativeSerializedSideFrame
import Theorems.hex_b5.hex_42.Thm_DynApproxIdx_Main_native_load_partition_arguments_from_job
import Theorems.hex_5e.hex_16.Thm_DynApproxIdx_Main_native_resume_compression_after_partition_preparation
import Theorems.hex_0f.hex_8d.Thm_DynApproxIdx_Main_native_prepare_substring_partition_plane
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringPassInput NumericParsePass NativeNumericFormation NativeOrderedLookup SignatureArena OrderedNameTable
open NativeReadyPartitionInvocation NativePrepareSerializedSidePlan NativeFragmentEndpoint NativeSubstringLayerSplit NativeParseInfo
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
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
private theorem optFits {B R top} (x : Table) (s : NatState) (r : ℕ) (p : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with | none => change s.mem r=0 at p;omega | some t => have h := (LayerControllerArena.before _ p).2;omega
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
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [NativeLazyParseSide.cell,side,flag] using h
private theorem sameEnd (name : ParseSymbol→ℕ) (x : Option FragmentRow) :
    NativePartitionArmArguments.EndWords (packet name x)=[(nameWord name x).1,(nameWord name x).2] := by
  cases x <;>rfl

theorem solution : NativePrepareSerializedSidePlan.FrameSpec := by
  intro σ w N base topLog pc a p perm temp P ω c
  dsimp only
  intro pos ⟨loadW,inputW,cursorW,routeW,saveW,bumpW⟩ baseR layout safe original candidates expected topB topFit sideDst ends sign
    r40 r41 r42 r43 r60 here entry oldP oldT
  let s:=TemporarySideJournal.observe c
  let vi:=hypothetical a s
  have layoutSafe:=safe
  obtain ⟨heap,wp,leftP,rightP,sd,hd,td,hq,tq,qs,qf⟩:=layoutSafe
  have reusable:=original
  change a.ready (cap σ) vi at original
  obtain ⟨good,safeB,bf,big,cnt,positive,raw,ncap,topLow,hl,hc,il,ic,sep,heapSp,scratch,capLast,r62,r63,rec,⟨root,hw,tree⟩,
    lp,rp,la,rb,lr,rr,le,re,lh,rh,plane,model,widths,choice,fit⟩:=original
  have gcopy:=good
  obtain ⟨wl,wh,bl,bh,leftLow,leftHigh,rightLow,rightHigh,gcap,valid⟩:=gcopy
  have memEQ (i : ℕ) (zone : i < a.job.plan.sideBase ∨ a.job.plan.dst ≤ i) : s.mem i=vi.mem i := by
    have no : ¬(a.job.plan.sideBase ≤ i ∧ i<a.job.plan.sideBase+a.job.plan.radix) := by omega
    simp [vi,hypothetical,no]
  have pre62 : s.mem 62=a.instruction := (memEQ _ (.inl (by omega))).trans r62
  have pre63 : s.mem 63=a.header := (memEQ _ (.inl (by omega))).trans r63
  have tuple : NativePartitionArmArguments.jobWords a.job.plan=a.arm.words a.name := by
    unfold NativePartitionArmArguments.jobWords Arm.words
    rw [lp,rp,la.length_eq,rb.length_eq,le,re,sameEnd,sameEnd]
    rfl
  have arg : wordsAt s.mem a.instruction (NativePartitionArmArguments.jobWords a.job.plan) := by
    rw [tuple]
    intro i hi;exact (memEQ _ (.inr (by omega))).trans (rec i hi)
  have oldHdr : wordsAt s.mem a.header (beforeWords a.job root) := by
    intro i hi;exact (memEQ _ (.inr (by omega))).trans (hw i hi)
  have rootSmall : root<cap σ := by
    have h:=optFits _ _ _ tree (by omega : a.job.top<cap σ)
    simpa [NatState.put] using h
  have headerFit : ∀j∈beforeWords a.job root,j<cap σ := by
    intro j h
    simp only [beforeWords,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have handles (xs : List ℕ) (addr : ℕ) (limit:addr+6*xs.length ≤ a.job.plan.sideBase)
      (h : Handles vi.mem addr xs) : Handles s.mem addr xs := by
    induction xs generalizing addr with
    | nil=>trivial
    | cons hd tl ih=>simp only [List.length_cons] at limit;exact ⟨(memEQ _ (.inl (by omega))).trans h.1,ih _ (by omega) h.2⟩
  have tables (b : Packet) (h:b∈a.job.plan.items) : s.mem (a.job.plan.widthBase+b.1)=a.job.w b.1 ∧ s.mem (a.job.plan.sideBase+b.1) ≤ 1 :=
    have br: b.1<a.job.plan.radix := (valid b h).1
    ⟨(memEQ _ (.inl (by omega))).trans (plane b h).1,(candidates b h).2⟩
  have inputsFit : ∀v∈NativePartitionArmArguments.jobWords a.job.plan,v<cap σ := tuple.symm ▸ fit
  obtain ⟨u,act,ready,got59,got61,ui,uo,fr⟩:=
    native_load_partition_arguments_from_job.1 (cap σ) a.instruction a.header a.job.base a.job.top root a.job.last a.job.plan a.job.w s good
      (by omega) (by omega) ic (by omega) pre62 pre63 arg oldHdr inputsFit headerFit (fun b h=>(positive b h).1)
      (handles _ _ leftP lh) (handles _ _ rightP rh) tables
  have tailAt := rightAt (A:=NativePartitionArmArguments.program.emit.code pc) (B:=NativePreparePartitionPlane.code (afterLoad pc)) here
  rw [blen] at tailAt
  change At P (afterLoad pc) _ at tailAt
  obtain ⟨n,nt,point,link,inside,firstPeak⟩:=
    native_command_link NativePartitionArmArguments.program native_load_partition_arguments_from_job.2 σ w loadW s u 13 act P ω pc c entry
      (leftAt here) ⟨fun _ _=>rfl,rfl,rfl⟩
  let d:=run P ω c n
  have keep (i : ℕ) (outer:Outside 64 i) (clear:i∉NativePartitionArmArguments.changed) : d.mem i=c.mem i := by
    exact BitVec.eq_of_toNat_eq ((link.mem i outer).trans (fr i clear))
  have hiKeep (i : ℕ) (large:128 ≤ i) : d.mem i=c.mem i :=
    keep _ (.inr large) (by simp [NativePartitionArmArguments.changed,NativePartitionArmArguments.fields];omega)
  have regs (i : ℕ) (tiny:i<64) (clear:i∉NativePartitionArmArguments.changed) := congrArg BitVec.toNat (keep i (.inl tiny) clear)
  have transferred (x y : ℕ) (floor1:128 ≤ x) (floor2:128 ≤ y) (known : Cache) (stored:cached c.mem x y N known) : cached d.mem x y N known := by
    intro i hi;exact copyCell _ (hiKeep _ (by omega)) (hiKeep _ (by omega)) (stored i hi)
  have layout2:=layout
  obtain ⟨flo,ps,pf,qs',qf',br⟩:=layout2
  have trueReady : NativeSideRequestInput.Input a.job.plan a.job.w (TemporarySideJournal.observe d) := by
    obtain ⟨a47,a46,a30,a29,a33,a32,a35,arrL,arrR,endL,endR,tab⟩:=ready
    have mv (xs : List ℕ) (p' : ℕ) (floor:128 ≤ p') (h:Handles u.mem p' xs) : Handles (TemporarySideJournal.observe d).mem p' xs := by
      induction xs generalizing p' with
      | nil=>trivial
      | cons hd tl ih=>exact ⟨(link.mem _ (.inr (by omega))).trans h.1,ih _ (by omega) h.2⟩
    have endpoint (r v : ℕ) (hr:r<64) (hv:v<64) (e : EndRow) (h:EndRegs u r v e) : EndRegs (TemporarySideJournal.observe d) r v e := by
      cases e with
      | none=>exact (link.mem v (.inl hv)).trans h
      | some x=>exact ⟨(link.mem r (.inl hr)).trans h.1,(link.mem v (.inl hv)).trans h.2.1,h.2.2⟩
    refine ⟨(link.mem 47 (.inl (by decide))).trans a47,(link.mem 46 (.inl (by decide))).trans a46,
      (link.mem 30 (.inl (by decide))).trans a30,(link.mem 29 (.inl (by decide))).trans a29,
      (link.mem 33 (.inl (by decide))).trans a33,(link.mem 32 (.inl (by decide))).trans a32,
      (link.mem 35 (.inl (by decide))).trans a35,mv _ _ leftLow arrL,mv _ _ rightLow arrR,
      endpoint _ _ (by decide) (by decide) _ endL,endpoint _ _ (by decide) (by decide) _ endR,?_⟩
    intro b hb
    have actual:=tab b hb
    exact ⟨(link.mem _ (.inr (by omega))).trans actual.1,
      (link.mem _ (.inr (by omega))).trans_le actual.2⟩
  obtain ⟨m,mt,finish,coins,per,tmp,new60,log,bits,di,doo,frame,regframe,active,peak⟩:=
    native_prepare_substring_partition_plane σ w N base topLog (afterLoad pc) a.job.plan a.job.w p perm temp P ω d pos inputW cursorW routeW saveW bumpW baseR
      layout good (fun b h=>(candidates b h).1) topB topFit sideDst ends sign
      ((link.mem 61 (.inl (by decide))).trans got61)
      ((regs 40 (by decide) (by decide)).trans r40) ((regs 41 (by decide) (by decide)).trans r41)
      ((regs 42 (by decide) (by decide)).trans r42) ((regs 43 (by decide) (by decide)).trans r43)
      ((link.mem 59 (.inl (by decide))).trans got59) ((regs 60 (by decide) (by decide)).trans r60)
      trueReady tailAt point (transferred _ _ flo (by omega) _ oldP) (transferred _ _ (by omega) (by omega) _ oldT)
  have coin := (firstPeak n le_rfl).1
  rw [coin] at coins tmp new60 log bits frame
  let f:=run P ω d m
  have keepRegs (i : ℕ) (small:i<64) (c1:i∉NativePreparePartitionPlane.regs) (c2:i∉NativePartitionArmArguments.changed) : f.mem i=c.mem i :=
    (regframe i small c1).trans (keep i (.inl small) c2)
  have resumed := native_resume_compression_after_partition_preparation (cap σ) w N topLog a p perm temp ω c f pos safe reusable
    (fun b h=>(candidates b h).1)
    (fun i lo rg no g2 nl=>(frame i lo rg no g2 nl).trans (hiKeep i lo))
    (keepRegs 62 (by decide) (by decide) (by decide)) (keepRegs 63 (by decide) (by decide) (by decide))
    (fun b hb=>by obtain ⟨v,hv,word⟩:=bits b hb;rw [expected b hb] at hv;cases hv;exact ⟨expected b hb,word⟩)
  have combine : run P ω c (n+m)=f := splitTime P ω c n m
  have leadCost : n ≤ 13*(NativePartitionArmArguments.program.emit.size+2) := by simpa only [Nat.mul_comm] using nt
  refine ⟨n+m,by unfold cost;omega,?_⟩
  rw [combine]
  refine ⟨finish,resumed,coins,per,tmp,new60,log,di.trans (link.input.trans ui),doo.trans (link.output.trans uo),?_,?_,?_,?_⟩
  · intro i lo gaps avoid logGap addr
    exact (frame i lo gaps avoid logGap addr).trans (hiKeep i lo)
  · intro i lo no
    obtain ⟨l,r⟩:=Finset.notMem_union.mp no
    exact keepRegs i lo r l
  · intro j hj
    by_cases small : j<n
    · exact (inside _ small).2.2
    have eq : run P ω c j=run P ω d (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq];exact active _ (by omega)
  · intro j hj
    by_cases small : j ≤ n
    · have enn : (↑j:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast hj
      exact ((firstPeak _ small).2.trans (add_le_add le_rfl enn)).trans le_self_add
    have eq : run P ω c j=run P ω d (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
    rw [eq]
    calc
      _ ≤ usedCells d+↑m+↑(7*a.job.plan.items.length) := peak _ (by omega)
      _ ≤ usedCells c+↑n+↑m+↑(7*a.job.plan.items.length) := add_le_add (add_le_add (firstPeak n le_rfl).2 le_rfl) le_rfl
      _ = _ := by push_cast;abel
