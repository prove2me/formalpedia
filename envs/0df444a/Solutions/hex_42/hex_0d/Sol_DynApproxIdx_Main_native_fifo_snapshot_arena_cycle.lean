-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_snapshot_arena_cycle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:27.415639+00:00
-- url     : https://prove2.me/submissions/93740602-53d5-42fc-99cf-5bd5289ebd4d

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
import Theorems.hex_ed.hex_9c.Thm_DynApproxIdx_Main_native_fifo_seeded_snapshot

open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem planCount (n : ℕ) (edits : List Op) : (TextScan.editPlans n edits).length=edits.length :=by
  induction edits generalizing n with
  | nil=>rfl
  | cons o os ih=>simp [TextScan.editPlans,ih]
private theorem wordsLength (f : List TextScan) : (TextScan.words f).length=2*f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih => change (TextScan.words xs).length+2=2*(xs.length+1); omega


private theorem slotCongr {w a s : ℕ} {c d : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ScanSlot d a s f := by
  have fit:=h.fits
  refine ⟨fit,(mem _ (by unfold inSpan; omega)).trans h.count,?_,?_⟩
  · intro j hj; have l:=hj; rw [wordsLength] at l
    exact (mem _ (by unfold inSpan; omega)).trans (h.data _ hj)
  · intro j hj hjs; exact (mem _ (by unfold inSpan; omega)).trans (h.slack _ hj hjs)
private theorem zeroCongr {w a s : ℕ} {c d : Config w} (h : ZeroRange c a s)
    (mem : ∀ i, inSpan a s i → d.mem i=c.mem i) : ZeroRange d a s := by
  intro i hi
  exact (mem _ (by unfold inSpan; omega)).trans (h i hi)

private theorem extendZero {w a n s : ℕ} {c : Config w} (h : ZeroRange c a n) (bound : n  ≤  s)
    (slack : ZeroRange c (a+n) (s-n)) : ZeroRange c a s := by
  intro i hi
  by_cases inside:i < n
  · exact h _ inside
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show n  ≤  i by omega)
    simpa only [Nat.add_assoc] using slack j (by omega)
private theorem tailZero {w a n s : ℕ} {c : Config w} (h : ZeroRange c a s) (bound:n  ≤  s) :
    ZeroRange c (a+n) (s-n) := by
  intro j hj; simpa only [Nat.add_assoc] using h (n+j) (by omega)
private theorem subSpan {a k n i : ℕ} (sub : inSpan a k i) (h : k  ≤  n) : inSpan a n i := by
  unfold inSpan at *; omega
private theorem logCongr {w b size n : ℕ} {c d : Config w} {edits : List Op}
    (h : EditArray c b size n edits) (eq : ∀ i,inSpan b size i → d.mem i=c.mem i) : EditArray d b size n edits :=by
  obtain ⟨len,slots,tail⟩:=h
  refine ⟨len,?_,?_⟩
  · intro j f hj
    have bound:=List.getElem?_eq_some_iff.mp hj |>.1
    rw [planCount] at bound
    apply slotCongr (slots j f hj)
    intro i hi;exact eq i (by unfold inSpan at *;omega)
  · apply zeroCongr tail
    intro i hi;exact eq _ (by unfold inSpan at *;omega)
private theorem apartOut {a m b n i : ℕ} (h : scanApart a m b n) (inside : inSpan a m i) : ¬inSpan b n i :=by
  unfold inSpan scanApart at *;omega
private theorem apartShrink {a m b n x y : ℕ} (h : scanApart a m b n) (u:x ≤ m) (v:y ≤ n) : scanApart a x b y:=by
  unfold scanApart at *;omega
private theorem textPrefix {w a s n : ℕ} {c : Config w} {f : List TextScan} (h : ScanSlot c a s f)
    (fits : 1+2*f.length ≤ n) (sub:n ≤ s) : ScanSlot c a n f:=⟨fits,h.count,h.data,fun _ lo hi=>h.slack _ lo (lt_of_lt_of_le hi sub)⟩
private theorem logTail {w b s n size : ℕ} {c : Config w} {edits : List Op} (h : EditArray c b s n edits)
    (enough:7*edits.length ≤ size) (sub:size ≤ s) : ZeroRange c (b+size) (s-size) :=by
  obtain ⟨_,_,tail⟩:=h
  intro i hi
  have atI:=tail (size-7*edits.length+i) (by omega)
  convert atI using 2; omega
private theorem logEmpty {w b size n : ℕ} {c : Config w} (h : ZeroRange c b size) : EditArray c b size n []:=by
  refine ⟨by simp,?_,by simpa using h⟩
  intro j f nf;simp [TextScan.editPlans] at nf
private structure Geometry (w b : ℕ) (a : Layout) : Prop where
  total : 2*b=a.size
  size : 31 ≤ a.size
  lower (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : 31 ≤ j
  upper (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : j+a.size+4<2^(w-1)
  pr : scanApart a.previous a.size a.result a.size
  pf : scanApart a.previous a.size a.frozen a.size
  pa : scanApart a.previous a.size a.active a.size
  ps : scanApart a.previous a.size a.scratch a.size
  rf : scanApart a.result a.size a.frozen a.size
  ra : scanApart a.result a.size a.active a.size
  rs : scanApart a.result a.size a.scratch a.size
  fa : scanApart a.frozen a.size a.active a.size
  fs : scanApart a.frozen a.size a.scratch a.size
  as' : scanApart a.active a.size a.scratch a.size
private theorem geometry (w : ℕ) (swapped : Bool) (atLeast:11 ≤ w) : Geometry w (2^(w-6)) (physical w swapped) :=by
  let b:=2^(w-6)
  have split : 2*b=2^(w-5):=by rw [show w-5=(w-6)+1 by omega,pow_succ];exact Nat.mul_comm _ _
  have width : 2^(w-1)=16*(2^(w-5)):=by rw [show w-1=(w-5)+4 by omega,pow_add];norm_num;omega
  have large : 64 ≤ 2^(w-5):=Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ w-5 by omega)
  cases swapped <;> constructor <;> simp only [physical,Bool.false_eq_true,if_false,if_true,scanApart] <;> intros
  all_goals try simp_all only [List.mem_cons,List.not_mem_nil,or_false]
  all_goals omega
private theorem enough (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w) (old m n : ℕ)
    (oldBound:old ≤ maxLen k σ) (count:m ≤ phaseLength old) (textBound:n ≤ old) :
    11 ≤ w ∧ 7*(2^Nat.clog 2 m) ≤ 2^(w-6) ∧ 1+2*n ≤ 2^(w-6) :=by
  let u:=widthReq k σ
  have allFit : maxLen k σ+maxWord σ+3  ≤  2^u:=Nat.le_pow_clog (by decide : 1<2) _
  change 12*u ≤ w at wide
  have u2:2 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at allFit <;>omega
  have mFit:m ≤ 2^u:=by unfold phaseLength at count;omega
  have power:2^Nat.clog 2 m ≤ 2^u:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.clog_le_of_le_pow mFit)
  have extra:2^(u+3) ≤ 2^(w-6):=Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  rw [pow_add] at extra;norm_num at extra;omega

theorem solution (worker : FrozenSnapshotSpec) (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w)
    (swapped : Bool) (old now : ℕ) (T : List ℕ) (edits openEdits : List Op)
    (current : 2 ≤ now) (drift:old ≤ now+phaseLength old) (before:T.length ≤ old)
    (arrivals:edits.length ≤ phaseLength old) (global:old ≤ maxLen k σ) (η : ℕ→BitVec w) (c : Config w) :
    let a:=physical w swapped; let next:=edits.foldl (fun x o=>o.apply x) T;
    Seed a c T edits → Frozen a c T edits → EditArray c a.active a.size next.length openEdits → Confined a c →
    ∃ steps, steps  ≤  ((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now)) ∧
      (∀ j < steps,jobRunning seededSnapshot (run seededSnapshot η c j)) ∧
      let d:=run seededSnapshot η c steps;
      d.pc=280 ∧ IsCompleted seededSnapshot d ∧ Rebuilt a d next ∧
      Frozen a.rotate d next openEdits ∧ EditArray d a.rotate.active a.size (openEdits.foldl TextScan.nextLength next.length) [] ∧
      Confined a.rotate d ∧
      ∀ j  ≤  steps,let z:=run seededSnapshot η c j;z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
        usedCells z ≤ usedCells c+(115+45*(2^Nat.clog 2 edits.length)+2*T.length:ℕ) :=by
  let a:=physical w swapped;let next:=edits.foldl (fun x o=>o.apply x) T;let b:=2^(w-6)
  dsimp only
  intro seed frozen active confined
  obtain ⟨lw,workFit,textFit⟩:=enough k w σ wide old edits.length T.length global arrivals before
  have g : Geometry w b a:=geometry w swapped lw
  have tot:=g.total;have sub:b ≤ a.size:=by omega
  obtain ⟨hp,hin,r20,r21,r22,r23,r25,r26,r27,r28,r29,r30⟩:=seed
  obtain ⟨text,logs,blank,free⟩:=frozen
  change ScanSlot c a.previous a.size (T.map TextScan.emit) at text
  change EditArray c a.frozen a.size T.length edits at logs
  change ZeroRange c a.result a.size at blank
  change ZeroRange c a.scratch a.size at free
  have upto:edits.length ≤ 2^Nat.clog 2 edits.length:=Nat.le_pow_clog (by decide : 1<2) _
  have logFit:7*edits.length ≤ b:=by dsimp only [b];omega
  have bf:31 ≤ a.frozen:=g.lower _ (by simp)
  have bs:31 ≤ a.scratch:=g.lower _ (by simp)
  have bp:31 ≤ a.previous:=g.lower _ (by simp)
  have br:31 ≤ a.result:=g.lower _ (by simp)
  have ba:31 ≤ a.active:=g.lower _ (by simp)
  have upF:=g.upper a.frozen (by simp);have upS:=g.upper a.scratch (by simp)
  have upP:=g.upper a.previous (by simp);have upR:=g.upper a.result (by simp)
  have readOld:=textPrefix text (n:=b) (by simpa [b] using textFit) sub
  obtain ⟨steps,deadline,running,pc,done,out,cleanP,cleanF,cleanS,frame,pTrace⟩:=
    native_fifo_seeded_snapshot worker old now T edits current drift before arrivals w η c a.frozen a.scratch a.previous a.result b
      hp hin r20 r21 r22 r23 r25 r26 r27 r28 r29 r30 bf bs bp br workFit textFit (by omega) (by omega) (by omega) (by omega)
      (apartShrink g.fs sub sub) (apartShrink g.pf sub sub) (apartShrink g.ps sub sub)
      (apartShrink g.rf.symm sub (by omega)) (apartShrink g.rs.symm sub (by omega)) (apartShrink g.pr sub (by omega))
      logs.2.1 (fun i hi=>logs.2.2 i (by omega)) (fun i hi=>free i (by omega)) readOld (by simpa only [tot] using blank)
  let d:=run seededSnapshot η c steps
  change ScanSlot d a.result (2*b) (next.map TextScan.emit) at out
  rw [tot] at out
  change ∀ i≥31,¬inSpan a.previous b i → ¬inSpan a.frozen b i → ¬inSpan a.scratch b i → ¬inSpan a.result (2*b) i → d.mem i=c.mem i at frame
  rw [tot] at frame
  have preserveOther (i : ℕ) (lo:31 ≤ i) (p:¬inSpan a.previous a.size i) (f:¬inSpan a.frozen a.size i)
      (s:¬inSpan a.scratch a.size i) (r:¬inSpan a.result a.size i) : d.mem i=c.mem i:=
    frame i lo (fun h=>p (subSpan h sub)) (fun h=>f (subSpan h sub)) (fun h=>s (subSpan h sub)) r
  have completeZero (base : ℕ) (oldTail:ZeroRange c (base+b) (a.size-b)) (short:ZeroRange d base b)
      (outside : ∀ i, inSpan (base+b) (a.size-b) i → d.mem i=c.mem i) : ZeroRange d base a.size:=
    extendZero short sub (zeroCongr oldTail outside)
  have textTail:ZeroRange c (a.previous+b) (a.size-b):=by
    intro i hi; have bound:1+2*(T.map TextScan.emit).length ≤ b:=by simpa [b] using textFit
    simpa only [Nat.add_assoc] using text.slack (b+i) (by omega) (by omega)
  have pClear:ZeroRange d a.previous a.size:=by
    apply completeZero _ textTail cleanP
    intro i hi;have full:inSpan a.previous a.size i:=by unfold inSpan at *;omega
    exact frame i (by unfold inSpan at *;omega) (by unfold inSpan at *;omega)
      (fun h=>apartOut g.pf full (subSpan h sub)) (fun h=>apartOut g.ps full (subSpan h sub)) (apartOut g.pr full)
  have fClear:ZeroRange d a.frozen a.size:=by
    apply completeZero _ (logTail logs logFit sub) cleanF
    intro i hi;have full:inSpan a.frozen a.size i:=by unfold inSpan at *;omega
    exact frame i (by unfold inSpan at *;omega) (fun h=>apartOut g.pf.symm full (subSpan h sub))
      (by unfold inSpan at *;omega) (fun h=>apartOut g.fs full (subSpan h sub)) (apartOut g.rf.symm full)
  have sClear:ZeroRange d a.scratch a.size:=by
    apply completeZero _ (tailZero free sub) cleanS
    intro i hi;have full:inSpan a.scratch a.size i:=by unfold inSpan at *;omega
    exact frame i (by unfold inSpan at *;omega) (fun h=>apartOut g.ps.symm full (subSpan h sub))
      (fun h=>apartOut g.fs.symm full (subSpan h sub)) (by unfold inSpan at *;omega) (apartOut g.rs.symm full)
  have act:EditArray d a.active a.size next.length openEdits:=by
    apply logCongr active;intro i hi;change inSpan a.active a.size i at hi
    exact preserveOther i (by unfold inSpan at hi;omega) (apartOut g.pa.symm hi) (apartOut g.fa.symm hi) (apartOut g.as' hi) (apartOut g.ra.symm hi)
  refine ⟨steps,deadline,running,pc,done,⟨out,pClear,fClear,sClear⟩,⟨out,act,pClear,sClear⟩,logEmpty fClear,?_,pTrace⟩
  intro i lo r p act' f s
  exact (preserveOther i lo p f s r).trans (confined i lo p r f act' s)
