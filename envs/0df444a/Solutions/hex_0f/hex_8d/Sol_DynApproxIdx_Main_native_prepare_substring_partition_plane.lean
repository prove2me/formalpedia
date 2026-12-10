-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_substring_partition_plane
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:41:06.587222+00:00
-- url     : https://prove2.me/submissions/0bb9f63e-079b-4c78-8b27-05d6a11f6838
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_86.hex_c3.Def_DynApproxIdx_Main_NativePreparePartitionPlane
import Theorems.hex_5f.hex_d7.Thm_DynApproxIdx_Main_native_prepare_query_side_requests
import Theorems.hex_40.hex_a1.Thm_DynApproxIdx_Main_native_materialize_all_query_partition_bits
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringPassInput NativeNumericFormation NativePreparePartitionPlane
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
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
  cases v <;>simpa [cell,side,flag] using h
theorem solution : NativePreparePartitionPlane.Spec := by
  intro σ w N base top pc g width p perm temp P ω c pos iw cw routeW sw aw rb lay good names baseTop topRoom sideEnd packetsEnd
    signed r61 r40 r41 r42 r43 r59 r60 input here entry per tmp
  let ids:=g.items.map Prod.fst
  let ending:=g.dst+3*g.items.length
  have lay2:=lay
  obtain ⟨floor,ps,pf,qs,qf,bc⟩:=lay2
  have dstFloor : 128 ≤ g.sideBase := by obtain ⟨_,_,h,_,_,_,_,_,_,_⟩:=good;exact h
  have endCap : ending<cap σ := by change g.dst+3*g.items.length < cap σ;omega
  have right := rightAt (A:=NativeSideRequestInput.program.emit.code pc)
    (B:=cursors.emit.code (cursorAt pc) ++ NativeReadSideBatch.code (scanAt pc)) here
  rw [blen] at right
  change At P (cursorAt pc) _ at right
  have last := rightAt (A:=cursors.emit.code (cursorAt pc)) (B:=NativeReadSideBatch.code (scanAt pc)) right
  rw [blen] at last
  change At P (scanAt pc) _ at last
  obtain ⟨n,nt,point,old35,pack,ai,ao,alo,ahi,aActive,aPeak⟩:=
    native_prepare_query_side_requests σ w g width (observe c) P ω pc c good input iw (leftAt here) entry ⟨fun _ _=>rfl,rfl,rfl⟩
  let a:=run P ω c n
  let s:=observe a
  have copyA (r : ℕ) (lo:r<64) (clear:r∉({30,33,35}:Finset ℕ)) := congrArg BitVec.toNat (alo r lo clear)
  have a61 := (copyA 61 (by decide) (by decide)).trans r61
  let z:=s.put 57 g.dst
  let u:=z.put 58 ending
  have z35 : z.mem 35=ending := (keep _ _ _ _ (by decide)).trans old35
  have aStart : BEval (cap σ) cursors s 2 u := .seq (setV (regV s 61 g.dst (by decide) (by omega) a61))
    (setV (regV z 35 ending (by decide) endCap z35))
  obtain ⟨m,mt,mp,match_,mActive,mPeak⟩:=
    native_command_link cursors (by simp [cursors,Cmd.room,Expr.need]) σ w cw s u 2 aStart P ω (cursorAt pc) a point (leftAt right) ⟨fun _ _=>rfl,rfl,rfl⟩
  let b:=run P ω a m
  have cp57 : (b.mem 57).toNat=g.dst := (match_.mem _ (.inl (by decide))).trans (by simp [u,z,NatState.put])
  have cp58 : (b.mem 58).toNat=ending := (match_.mem _ (.inl (by decide))).trans (by simp [u,NatState.put])
  have sameB (r : ℕ) (ext:Outside 64 r) (clear:r≠57 ∧ r≠58) : b.mem r=a.mem r := by
    apply BitVec.eq_of_toNat_eq
    exact (match_.mem _ ext).trans ((keep _ _ _ _ clear.2).trans (keep _ _ _ _ clear.1))
  have beforeB (r : ℕ) (low:r<64) (clear:r∉({30,33,35,57,58}:Finset ℕ)) : b.mem r=c.mem r := by
    have oth : r≠30 ∧ r≠33 ∧ r≠35 ∧ r≠57 ∧ r≠58 := by simpa [Finset.mem_insert,not_or] using clear
    exact (sameB r (.inl low) ⟨oth.2.2.2.1,oth.2.2.2.2⟩).trans (alo r low (by simp [oth]))
  have highB (r : ℕ) (low:128 ≤ r) (gap:r < g.dst ∨ ending ≤ r) : b.mem r=c.mem r :=
    (sameB r (.inr low) (by omega)).trans (ahi r low gap)
  have regsB : Setup p g.sideBase g.dst ending top b :=
    ⟨(congrArg BitVec.toNat (beforeB 40 (by decide) (by decide))).trans r40,
      (congrArg BitVec.toNat (beforeB 41 (by decide) (by decide))).trans r41,
      (congrArg BitVec.toNat (beforeB 42 (by decide) (by decide))).trans r42,
      (congrArg BitVec.toNat (beforeB 43 (by decide) (by decide))).trans r43,cp57,cp58,
      (congrArg BitVec.toNat (beforeB 59 (by decide) (by decide))).trans r59,
      (congrArg BitVec.toNat (beforeB 60 (by decide) (by decide))).trans r60⟩
  have transfer {wp wf : ℕ} (fp:p.persistentSide ≤ wp) (ff:p.persistentSide ≤ wf) (known : Cache) (ok:cached c.mem wp wf N known) : cached b.mem wp wf N known := by
    intro i hi
    exact copyCell _ (highB _ (by omega) (.inr (by omega))) (highB _ (by omega) (.inr (by omega))) (ok i hi)
  have packMove {x : ℕ} {l : List ℕ} (low:128 ≤ x) (h:packAt a.mem x l) : packAt b.mem x l := by
    induction l generalizing x with
    | nil=>trivial
    | cons hd tl ih=>exact ⟨(congrArg BitVec.toNat (sameB x (.inr low) (by omega))).trans h.1,ih (by omega) h.2⟩
  have allFit (id : ℕ) (h:id∈ids) : id<N := by
    obtain ⟨item,hit,rfl⟩:=List.mem_map.mp h
    exact names item hit
  have lens : ids.length=g.items.length := List.length_map ..
  obtain ⟨k,kt,result,lastActive,lastPeak⟩:=
    native_materialize_all_query_partition_bits σ w N base g.dst ending top (scanAt pc) g.sideBase ids p perm temp P ω b
      pos routeW sw aw rb lay allFit baseTop (by simpa only [lens] using topRoom) dstFloor sideEnd
      (by simp [ending,lens]) packetsEnd signed last mp regsB (packMove (by omega) pack)
      (transfer le_rfl (by omega) _ per) (transfer (by omega) (by omega) _ tmp)
  let d:=run P ω b k
  have coinSame : b.coinPos=c.coinPos := (mPeak m le_rfl).1.trans (aPeak n le_rfl).1
  rw [coinSame] at result
  obtain ⟨finish,endRegs,coins,allP,allT,journal,plane,di,doo,lastFrame,outRegs⟩:=result
  have reach : run P ω c (n+m+k)=d := by rw [splitTime P ω c (n+m) k,splitTime P ω c n m]
  have largerK : k ≤ NativeReadSideBatch.charge*g.items.length+3 := by simpa only [lens] using kt
  refine ⟨n+m+k,by omega,?_⟩
  dsimp only
  rw [reach]
  refine ⟨finish,coins,allP,allT,endRegs.2.2.2.2.2.2.2,journal,?_,di.trans (match_.input.trans ai),doo.trans (match_.output.trans ao),
    ?_,?_,?_,?_⟩
  · intro item hit
    exact plane item.1 (List.mem_map.mpr ⟨item,hit,rfl⟩)
  · intro i lo gap skip logGap logSkip
    exact (lastFrame i lo skip logGap logSkip).trans (highB i lo gap)
  · intro i lo no
    have ⟨a,b⟩:=Finset.notMem_union.mp no
    exact (outRegs i lo b).trans (beforeB i lo a)
  · intro j hj
    by_cases small : j<n
    · exact aActive _ small
    by_cases mid : j<n+m
    · have eq : run P ω c j=run P ω a (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq];exact (mActive _ (by omega)).2.2
    have eq : run P ω c j=run P ω b (j-(n+m)) := by
      dsimp [b,a];rw [←splitTime,←splitTime,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
    rw [eq];exact lastActive _ (by omega)
  · intro j hj
    have limit : (↑(n+m):ℕ∞) ≤ ↑(n+m+k) := by exact_mod_cast (show n+m ≤ n+m+k by omega)
    have planeSpace : usedCells b ≤ usedCells c+↑(n+m) := by
      have bound: usedCells a ≤ usedCells c+↑n := (aPeak n le_rfl).2
      calc
        _ ≤ usedCells a+↑m := (mPeak m le_rfl).2
        _ ≤ (usedCells c+↑n)+↑m := add_le_add bound le_rfl
        _ = _ := by push_cast;abel
    by_cases small : j ≤ n
    · have upper : (↑j:ℕ∞) ≤ ↑(n+m+k) := by exact_mod_cast hj
      exact ((aPeak _ small).2.trans (add_le_add le_rfl upper)).trans le_self_add
    by_cases mid : j ≤ n+m
    · have eq : run P ω c j=run P ω a (j-n) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq]
      have h : (↑(j-n):ℕ∞) ≤ ↑m := by exact_mod_cast (show j-n ≤ m by omega)
      have bound: usedCells a ≤ usedCells c+↑n := (aPeak n le_rfl).2
      calc
        _ ≤ usedCells a+↑(j-n) := (mPeak _ (by omega)).2
        _ ≤ usedCells c+↑n+↑m := add_le_add bound h
        _ = usedCells c+↑(n+m) := by push_cast;abel
        _ ≤ _ := ((add_le_add le_rfl limit) : usedCells c+↑(n+m) ≤ usedCells c+↑(n+m+k)).trans le_self_add
    have eq : run P ω c j=run P ω b (j-(n+m)) := by
      dsimp [b,a];rw [←splitTime,←splitTime,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
    rw [eq]
    calc
      _ ≤ usedCells b+↑k+↑(7*ids.length) := lastPeak _ (by omega)
      _ ≤ usedCells c+↑(n+m)+↑k+↑(7*ids.length) := add_le_add (add_le_add planeSpace le_rfl) le_rfl
      _ = _ := by rw [lens];push_cast;abel
