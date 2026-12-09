-- Prove2me | solution 1 for DynBrooks.refresh_raw_bank_page_minimum
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:28:06.278899+00:00
-- url     : https://prove2.me/submissions/eede93d9-efd1-4078-8603-1f2f433d4a86

import Definitions.hex_fe.hex_34.Def_DynBrooks_RawBankPageMinimum

open DynBrooks DynApproxIdx.Main

private def tmp : Finset ℕ := {0,2,4,12,14}

private theorem slot_odd (k : ℕ) : directorySlot k % 2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private structure Frame {w : ℕ} (c d : Config w) (R : Finset ℕ) (t : ℕ) : Prop where
  pc : d.pc = c.pc+t
  mem : ∀ i ∉ R, d.mem i = c.mem i
  input : d.input = c.input
  output : d.output = c.output
  coins : d.coinPos = c.coinPos
  written : d.written ⊆ R ∪ c.written

private theorem Frame.start {w : ℕ} (c : Config w) (R : Finset ℕ) : Frame c c R 0 :=
  ⟨rfl, fun _ _ => rfl, rfl,rfl,rfl,Finset.subset_union_right⟩

private theorem Frame.assign {w t : ℕ} {c d : Config w} {R : Finset ℕ} (h : Frame c d R t)
    (i : ℕ) (hi : i ∈ R) (v : BitVec w) : Frame c (d.assign i v) R (t+1) := by
  refine ⟨by simp [Config.assign,h.pc,Nat.add_assoc],?_,h.input,h.output,h.coins,?_⟩
  · intro j hj
    have ne : j ≠ i := fun e => hj (e ▸ hi)
    simpa [Config.assign,Function.update_of_ne ne] using h.mem j hj
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union.mpr (Or.inl hi),h.written⟩

private theorem Frame.space {w t : ℕ} {c d : Config w} {R : Finset ℕ} (h : Frame c d R t) :
    usedCells d ≤ usedCells c + R.card := by
  let S := {i : ℕ | c.mem i ≠ 0}
  have sub : {i : ℕ | d.mem i ≠ 0} ⊆ S ∪ (R : Set ℕ) := by
    intro i hi
    by_cases hr : i ∈ R
    · exact Or.inr hr
    · exact Or.inl (by simpa [S,h.mem i hr] using hi)
  simpa [usedCells,S] using (Set.encard_mono sub).trans (Set.encard_union_le S R)

private theorem clock_next {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (t : ℕ) :
    run P η c (t+1) = step P η (run P η c t) := Function.iterate_succ_apply' _ _ _

private theorem Frame.weaken {w t} {c d : Config w} {R A : Finset ℕ} (h : Frame c d R t)
    (sub : R ⊆ A) : Frame c d A t :=
  ⟨h.pc,fun j hj => h.mem j (fun hr => hj (sub hr)),h.input,h.output,h.coins,
   h.written.trans (Finset.union_subset_union sub (fun _ x => x))⟩

private theorem slot_half (k : ℕ) : directorySlot k/2 = k/2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem sameSlot (a b : ℕ) (h : a/2=b/2) : directorySlot a=directorySlot b := by
  have := slot_odd a; have := slot_odd b; have := slot_half a; have := slot_half b; omega

private theorem nzDivide {w} (x : BitVec w) : x/x=if x=0 then 0 else 1 := by
  by_cases hx : x=0
  · simp [hx]
  · have h : (x == 0#w)=false := beq_eq_false_iff_ne.mpr hx
    rw [if_neg hx,BitVec.udiv_self,h]
    rfl

private def laneMinimum {w} (bucket even odd : BitVec w) : BitVec w :=
  (bucket - even/even) ||| (((odd/odd) ||| (even/even))-1)

private theorem laneCorrect {w} (hw : 0 < w) (s : BitVec w) (bank : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (B : BitVec w) (eq : B.toNat=directorySlot s.toNat) :
    let bucket := directorySlot s.toNat
    let even := 2*(bucket/2)
    laneMinimum B (cells (bank,even)) (cells (bank,even+1))=BitVec.ofNat w (bankPageMinimum cells bank bucket) := by
  let q := directorySlot s.toNat
  let k := 2*(q/2)
  have odd := slot_odd s.toNat
  have pair : q=k+1 := by dsimp [k,q]; omega
  have bo : B=BitVec.ofNat w q := by rw [← show B.toNat=q from eq]; simp
  have minus : B-1=BitVec.ofNat w k := by
    rw [bo,pair]
    change BitVec.ofNat w (k+1)-BitVec.ofNat w 1=BitVec.ofNat w k
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by have := Nat.one_lt_two_pow (by omega : w≠0); omega) (by omega)]
    simp
  have full : (0 : BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
  have sub0 (x : BitVec w) : x-0=x := BitVec.sub_zero x
  have or0 (x : BitVec w) : x ||| 0=x := BitVec.or_zero
  have zeroOr (x : BitVec w) : 0 ||| x=x := BitVec.zero_or
  have selfSub (x : BitVec w) : x-x=0 := BitVec.sub_self x
  change laneMinimum B (cells (bank,k)) (cells (bank,k+1))=_
  change _=BitVec.ofNat w (if cells (bank,k)≠0 then k else if cells (bank,k+1)≠0 then k+1 else 2^w-1)
  unfold laneMinimum
  simp only [nzDivide]
  by_cases e : cells (bank,k)=0 <;> by_cases o : cells (bank,k+1)=0
  · simp only [if_pos e,if_pos o,if_neg (not_not_intro e),if_neg (not_not_intro o)]
    rw [sub0,or0,full,BitVec.or_allOnes]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_allOnes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)]
  · simp only [if_pos e,if_neg o,if_neg (not_not_intro e),if_pos o]
    rw [sub0,or0,selfSub,or0,←pair,bo]
  · simp only [if_neg e,if_pos o,if_pos e]
    rw [zeroOr,selfSub,or0,minus]
  · simp only [if_neg e,if_neg o,if_pos e]
    rw [BitVec.or_self,selfSub,or0,minus]

set_option maxHeartbeats 1500000 in
theorem solution : RawBankPageMinimumSpec := by
  intro P entry link w base banks bank ω s cells hw high hb ep lane view
  let key := s.mem 6
  let bucket := directorySlot key.toNat
  let Z := key ||| 1
  let page := s.mem bucket
  let addr := page.toNat+payloadLane base bank
  let av (j : ℕ) := BitVec.ofNat w (addr+j)
  let even := 2*(bucket/2)
  let evenWord := s.mem addr
  let oddWord := s.mem (addr+2)
  let e := evenWord/evenWord
  let o := oddWord/oddWord
  let u := o ||| e
  let res := (Z-e) ||| (u-1)
  dsimp only
  intro cap
  change addr+4 < 2^w at cap
  have large : 28 ≤ addr := by dsimp [addr,payloadLane]; omega
  have atNat (j : ℕ) (hj : j≤4) : (av j).toNat=addr+j := by
    dsimp [av]; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have inc (j : ℕ) : av j+1=av (j+1) := by
    change BitVec.ofNat w (addr+j)+BitVec.ofNat w 1=BitVec.ofNat w (addr+(j+1))
    rw [BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have start : page+s.mem 8=av 0 := by
    change _=BitVec.ofNat w (page.toNat+payloadLane base bank+0)
    rw [Nat.add_zero,←lane,←BitVec.ofNat_add_ofNat]; simp
  have dirWord : Z.toNat=bucket := by simp [Z,key,bucket,directorySlot,BitVec.toNat_one hw]
  have odd := slot_odd key.toNat
  have pair : bucket=even+1 := by dsimp [bucket,even]; omega
  have evenFit : even < 2^w := by have := Z.toNat_lt_twoPow_of_le le_rfl; omega
  have oddFit : even+1 < 2^w := by rw [← pair,← dirWord]; exact Z.toNat_lt_twoPow_of_le le_rfl
  have di0 : directorySlot even=bucket := by apply sameSlot; have := slot_half key.toNat; dsimp [even,bucket]; omega
  have di1 : directorySlot (even+1)=bucket := by apply sameSlot; have := slot_half key.toNat; dsimp [even,bucket]; omega
  have val0 : evenWord=cells (bank,even) := by
    have vv := (view bank hb even evenFit).2
    simpa [evenWord,addr,page,payloadAddress,di0,show even%2=0 by dsimp [even]; omega] using vv
  have val1 : oddWord=cells (bank,even+1) := by
    have vv := (view bank hb (even+1) oddFit).2
    simpa [oddWord,addr,page,payloadAddress,di1,show (even+1)%2=1 by dsimp [even]; omega] using vv
  have correct : res=BitVec.ofNat w (bankPageMinimum cells bank bucket) := by
    change laneMinimum Z evenWord oddWord=_
    rw [val0,val1]; exact laneCorrect hw key bank cells Z dirWord
  have directoryFrame : bucket∉tmp := by simp only [tmp,Finset.mem_insert,Finset.mem_singleton]; change bucket%2=1 at odd; omega
  have dataFrame (j : ℕ) : (addr+j)∉tmp := by simp only [tmp,Finset.mem_insert,Finset.mem_singleton]; omega
  have baseFrame : addr∉tmp := by simpa using dataFrame 0
  have i0 : P[entry]?=some (.one 0) := by
    simpa [bankPageMinimumBlock] using link 0 (by decide)
  have i1 : P[entry+1]?=some (.bor 2 6 0) := by
    simpa [bankPageMinimumBlock] using link 1 (by decide)
  have i2 : P[entry+2]?=some (.load 4 2) := by
    simpa [bankPageMinimumBlock] using link 2 (by decide)
  have i3 : P[entry+3]?=some (.add 4 4 8) := by
    simpa [bankPageMinimumBlock] using link 3 (by decide)
  have i4 : P[entry+4]?=some (.load 12 4) := by
    simpa [bankPageMinimumBlock] using link 4 (by decide)
  have i5 : P[entry+5]?=some (.add 4 4 0) := by
    simpa [bankPageMinimumBlock] using link 5 (by decide)
  have i6 : P[entry+6]?=some (.add 4 4 0) := by
    simpa [bankPageMinimumBlock] using link 6 (by decide)
  have i7 : P[entry+7]?=some (.load 14 4) := by
    simpa [bankPageMinimumBlock] using link 7 (by decide)
  have i8 : P[entry+8]?=some (.udiv 12 12 12) := by
    simpa [bankPageMinimumBlock] using link 8 (by decide)
  have i9 : P[entry+9]?=some (.udiv 14 14 14) := by
    simpa [bankPageMinimumBlock] using link 9 (by decide)
  have i10 : P[entry+10]?=some (.bor 14 14 12) := by
    simpa [bankPageMinimumBlock] using link 10 (by decide)
  have i11 : P[entry+11]?=some (.sub 12 2 12) := by
    simpa [bankPageMinimumBlock] using link 11 (by decide)
  have i12 : P[entry+12]?=some (.sub 14 14 0) := by
    simpa [bankPageMinimumBlock] using link 12 (by decide)
  have i13 : P[entry+13]?=some (.bor 12 12 14) := by
    simpa [bankPageMinimumBlock] using link 13 (by decide)
  have i14 : P[entry+14]?=some (.add 4 4 0) := by
    simpa [bankPageMinimumBlock] using link 14 (by decide)
  have i15 : P[entry+15]?=some (.add 4 4 0) := by
    simpa [bankPageMinimumBlock] using link 15 (by decide)
  have i16 : P[entry+16]?=some (.store 4 12) := by
    simpa [bankPageMinimumBlock] using link 16 (by decide)
  have f0 := Frame.start s tmp
  have subset : tmp ⊆ insert (addr+4) tmp := Finset.subset_insert _ _
  let s1 := s.assign 0 (1)
  have f1 : Frame s s1 tmp 1 := f0.assign 0 (by simp [tmp]) _
  let s2 := s1.assign 2 (Z)
  have f2 : Frame s s2 tmp 2 := f1.assign 2 (by simp [tmp]) _
  let s3 := s2.assign 4 (page)
  have f3 : Frame s s3 tmp 3 := f2.assign 4 (by simp [tmp]) _
  let s4 := s3.assign 4 (av 0)
  have f4 : Frame s s4 tmp 4 := f3.assign 4 (by simp [tmp]) _
  let s5 := s4.assign 12 (evenWord)
  have f5 : Frame s s5 tmp 5 := f4.assign 12 (by simp [tmp]) _
  let s6 := s5.assign 4 (av 1)
  have f6 : Frame s s6 tmp 6 := f5.assign 4 (by simp [tmp]) _
  let s7 := s6.assign 4 (av 2)
  have f7 : Frame s s7 tmp 7 := f6.assign 4 (by simp [tmp]) _
  let s8 := s7.assign 14 (oddWord)
  have f8 : Frame s s8 tmp 8 := f7.assign 14 (by simp [tmp]) _
  let s9 := s8.assign 12 (e)
  have f9 : Frame s s9 tmp 9 := f8.assign 12 (by simp [tmp]) _
  let s10 := s9.assign 14 (o)
  have f10 : Frame s s10 tmp 10 := f9.assign 14 (by simp [tmp]) _
  let s11 := s10.assign 14 (u)
  have f11 : Frame s s11 tmp 11 := f10.assign 14 (by simp [tmp]) _
  let s12 := s11.assign 12 (Z-e)
  have f12 : Frame s s12 tmp 12 := f11.assign 12 (by simp [tmp]) _
  let s13 := s12.assign 14 (u-1)
  have f13 : Frame s s13 tmp 13 := f12.assign 14 (by simp [tmp]) _
  let s14 := s13.assign 12 (res)
  have f14 : Frame s s14 tmp 14 := f13.assign 12 (by simp [tmp]) _
  let s15 := s14.assign 4 (av 3)
  have f15 : Frame s s15 tmp 15 := f14.assign 4 (by simp [tmp]) _
  let s16 := s15.assign 4 (av 4)
  have f16 : Frame s s16 tmp 16 := f15.assign 4 (by simp [tmp]) _
  let s17 := s16.assign (addr+4) (res)
  have f17 : Frame s s17 (insert (addr+4) tmp) 17 := (f16.weaken subset).assign (addr+4) (by simp [tmp]) _
  have r1 : run P ω s 1=s1 := by
    change step P ω s=_
    simp only [step,ep,i0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [clock_next P ω s 1,r1]
    have m6 : s1.mem 6=s.mem 6 := f1.mem _ (by simp [tmp])
    have m0 : s1.mem 0=1 := by simp [s1,Config.assign]
    simp only [step,f1.pc,ep,i1,m6,m0,s2]
    rfl
  have r3 : run P ω s 3=s3 := by
    rw [clock_next P ω s 2,r2]
    have m2 : s2.mem 2=Z := by simp [s2,Config.assign]
    simp only [step,f2.pc,ep,i2,m2,dirWord,f2.mem _ directoryFrame,s3]
    rfl
  have r4 : run P ω s 4=s4 := by
    rw [clock_next P ω s 3,r3]
    have m4 : s3.mem 4=page := by simp [s3,Config.assign]
    have m8 : s3.mem 8=s.mem 8 := f3.mem _ (by simp [tmp])
    simp only [step,f3.pc,ep,i3,m4,m8,start,s4]
  have r5 : run P ω s 5=s5 := by
    rw [clock_next P ω s 4,r4]
    have m4 : s4.mem 4=av 0 := by simp [s4,Config.assign]
    simp only [step,f4.pc,ep,i4,m4,atNat 0 (by decide),Nat.add_zero,f4.mem _ baseFrame,s5]
    rfl
  have r6 : run P ω s 6=s6 := by
    rw [clock_next P ω s 5,r5]
    have m4 : s5.mem 4=av 0 := by simp [s5,s4,Config.assign]
    have m0 : s5.mem 0=1 := by simp [s5,s4,s3,s2,s1,Config.assign]
    simp only [step,f5.pc,ep,i5,m4,m0,inc 0,s6]
  have r7 : run P ω s 7=s7 := by
    rw [clock_next P ω s 6,r6]
    have m4 : s6.mem 4=av 1 := by simp [s6,Config.assign]
    have m0 : s6.mem 0=1 := by simp [s6,s5,s4,s3,s2,s1,Config.assign]
    simp only [step,f6.pc,ep,i6,m4,m0,inc 1,s7]
  have r8 : run P ω s 8=s8 := by
    rw [clock_next P ω s 7,r7]
    have m4 : s7.mem 4=av 2 := by simp [s7,Config.assign]
    simp only [step,f7.pc,ep,i7,m4,atNat 2 (by decide),f7.mem _ (dataFrame 2),s8]
    rfl
  have r9 : run P ω s 9=s9 := by
    rw [clock_next P ω s 8,r8]
    have m12 : s8.mem 12=evenWord := by simp [s8,s7,s6,s5,Config.assign]
    simp only [step,f8.pc,ep,i8,m12,s9]
    rfl
  have r10 : run P ω s 10=s10 := by
    rw [clock_next P ω s 9,r9]
    have m14 : s9.mem 14=oddWord := by simp [s9,s8,Config.assign]
    simp only [step,f9.pc,ep,i9,m14,s10]
    rfl
  have r11 : run P ω s 11=s11 := by
    rw [clock_next P ω s 10,r10]
    have m14 : s10.mem 14=o := by simp [s10,Config.assign]
    have m12 : s10.mem 12=e := by simp [s10,s9,Config.assign]
    simp only [step,f10.pc,ep,i10,m14,m12,s11]
    rfl
  have r12 : run P ω s 12=s12 := by
    rw [clock_next P ω s 11,r11]
    have m2 : s11.mem 2=Z := by simp [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,Config.assign]
    have m12 : s11.mem 12=e := by simp [s11,s10,s9,Config.assign]
    simp only [step,f11.pc,ep,i11,m2,m12,s12]
  have r13 : run P ω s 13=s13 := by
    rw [clock_next P ω s 12,r12]
    have m14 : s12.mem 14=u := by simp [s12,s11,Config.assign]
    have m0 : s12.mem 0=1 := by simp [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
    simp only [step,f12.pc,ep,i12,m14,m0,s13]
  have r14 : run P ω s 14=s14 := by
    rw [clock_next P ω s 13,r13]
    have m12 : s13.mem 12=Z-e := by simp [s13,s12,Config.assign]
    have m14 : s13.mem 14=u-1 := by simp [s13,Config.assign]
    simp only [step,f13.pc,ep,i13,m12,m14,s14]
    rfl
  have r15 : run P ω s 15=s15 := by
    rw [clock_next P ω s 14,r14]
    have m4 : s14.mem 4=av 2 := by simp [s14,s13,s12,s11,s10,s9,s8,s7,Config.assign]
    have m0 : s14.mem 0=1 := by simp [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
    simp only [step,f14.pc,ep,i14,m4,m0,inc 2,s15]
  have r16 : run P ω s 16=s16 := by
    rw [clock_next P ω s 15,r15]
    have m4 : s15.mem 4=av 3 := by simp [s15,Config.assign]
    have m0 : s15.mem 0=1 := by simp [s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
    simp only [step,f15.pc,ep,i15,m4,m0,inc 3,s16]
  have r17 : run P ω s 17=s17 := by
    rw [clock_next P ω s 16,r16]
    have m4 : s16.mem 4=av 4 := by simp [s16,Config.assign]
    have m12 : s16.mem 12=res := by simp [s16,s15,s14,Config.assign]
    simp only [step,f16.pc,ep,i16,m4,m12,atNat 4 (by decide),s17]
  have earlier {i : ℕ} (hi : i<17) : Frame s (run P ω s i) tmp i := by
    interval_cases i <;> (try simp only [r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16]) <;> assumption
  have all {i : ℕ} (hi : i≤17) : Frame s (run P ω s i) (insert (addr+4) tmp) i := by
    rcases lt_or_eq_of_le hi with he|rfl
    · exact (earlier he).weaken subset
    · rw [r17]; exact f17
  change (run P ω s 17).mem (addr+4)=_ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [r17]; simpa [s17,Config.assign] using correct
  · rw [r17]; change (s17.mem 4).toNat = addr+4
    simpa only [s17,s16,Config.assign,Function.update_of_ne (show 4≠addr+4 by omega),Function.update_self] using atNat 4 (by decide)
  · rw [r17]; change s17.mem 12=s17.mem (addr+4)
    simp [s17,s16,s15,s14,Config.assign,show 12≠addr+4 by omega]
  · intro a h0 h2 h4 h12 h14 ha
    exact (all (by decide : 17≤17)).mem _ (by simp only [tmp,Finset.mem_insert,Finset.mem_singleton]; tauto)
  · intro i hi
    refine ⟨?_,?_⟩
    · intro a h0 h2 h4 h12 h14
      exact (earlier hi).mem _ (by simp [tmp,h0,h2,h4,h12,h14])
    · rintro ⟨⟨a,look⟩,_⟩
      rw [(earlier hi).pc,ep,link i (by exact hi)] at look
      have hm := List.mem_of_getElem? look
      simp [bankPageMinimumBlock] at hm
  · intro i hi
    have H := all hi
    have card : (insert (addr+4) tmp).card=6 := by
      rw [Finset.card_insert_of_notMem (dataFrame 4)]
      decide
    exact ⟨H.pc.trans (by rw [ep]),H.input,H.output,H.coins,by simpa only [card,Nat.cast_ofNat] using H.space⟩
