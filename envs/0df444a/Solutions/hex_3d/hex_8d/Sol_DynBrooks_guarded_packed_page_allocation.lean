-- Prove2me | solution 1 for DynBrooks.guarded_packed_page_allocation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:35:52.330175+00:00
-- url     : https://prove2.me/submissions/2603e6ad-4fbd-4278-9fe5-cd6d5302f738

import Definitions.hex_12.hex_b9.Def_DynBrooks_PackedPageAllocation

open DynBrooks DynApproxIdx.Main

private def smallTemps : Finset ℕ := {0,2,4,8}
private def allTemps : Finset ℕ := {0,2,4,8,10,28,30}

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem pages_le {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ}
    (h : LiveDirectoryPages cells pages) : pages.length ≤ cells.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem append_page (pages : List ℕ) (bucket key : ℕ) (fresh : bucket ∉ pages) :
    pageNumber (pages++[bucket]) key = if key=bucket then pages.length+1 else pageNumber pages key := by
  by_cases hk : key=bucket
  · subst key
    simp [pageNumber,List.idxOf_append_of_notMem fresh]
  · by_cases hm : key ∈ pages
    · simp [pageNumber,hk,hm,List.idxOf_append_of_mem hm]
    · simp [pageNumber,hk,hm]

open Classical in
private theorem fits_msb {w E z : ℕ} (hw : 0<w) (h : bankFits E w z) :
    (BitVec.ofNat w (E+(E+1)*(z+2))).msb = decide (¬bankFits E w (z+1)) := by
  have two : 2^w=2^(w-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
  have eq : E+(E+1)*(z+2) = (E+(E+1)*(z+1))+(E+1) := by ring
  have extra : E+1≤E+(E+1)*(z+1) := by nlinarith
  unfold bankFits at h ⊢
  have fit : E+(E+1)*(z+2)<2^w := by omega
  simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  congr 1
  simp [Nat.add_assoc]

private theorem spaceForNew {w E z base stride n : ℕ} (hw : 0<w)
    (bounds : max (2*base) (2*stride) ≤ E) (hn : n≤z) (h : bankFits E w (z+1)) :
    2*(base+stride*(n+2))<2^w := by
  have half : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have he : 2*base≤E := (le_max_left _ _).trans bounds
  have hs : 2*stride≤E+1 := (le_max_right _ _).trans (bounds.trans (by omega))
  have m := Nat.mul_le_mul hs (show n+2≤z+2 by omega)
  unfold bankFits at h
  nlinarith only [half,he,m,h]

private theorem allocate_reads {w base banks stride n : ℕ}
    {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} {c d : Config w}
    (key : ℕ) (hbase : 16 ≤ base) (_hs : 0<stride) (hstride : 4*banks ≤ stride)
    (hc : 2*(base+stride*(n+2)) < 2^w) (hpages : pages.length=n)
    (live : LiveDirectoryPages cells pages) (fresh : directorySlot key ∉ pages)
    (old : BankPayloadView base banks c cells)
    (pointers : ∀ k, (c.mem (directorySlot k)).toNat = 2*stride*pageNumber pages (directorySlot k))
    (zero : ∀ b<banks, ∀ p<2, c.mem (2*stride*(n+1)+payloadLane base b+2*p)=0)
    (frame : ∀ a∉insert (directorySlot key) allTemps, d.mem a=c.mem a)
    (record : d.mem (directorySlot key) = BitVec.ofNat w (2*stride*(n+1))) :
    BankPayloadView base banks d cells ∧ ∀ k,
      (d.mem (directorySlot k)).toNat = 2*stride*pageNumber (pages++[directorySlot key]) (directorySlot k) := by
  have big (a : ℕ) (even : a%2=0) (lo : 32≤a) : d.mem a=c.mem a := by
    apply frame
    have := slot_odd key
    simp only [allTemps,Finset.mem_insert,Finset.mem_singleton]
    omega
  have ptr (k : ℕ) : (d.mem (directorySlot k)).toNat =
      if directorySlot k=directorySlot key then 2*stride*(n+1) else (c.mem (directorySlot k)).toNat := by
    by_cases hm : directorySlot k = directorySlot key
    · rw [if_pos hm,hm,record,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      nlinarith only [hc,_hs]
    · rw [if_neg hm,frame]
      have := slot_odd k
      simp only [allTemps,Finset.mem_insert,Finset.mem_singleton]
      omega
  refine ⟨?_,?_⟩
  · intro b hb k hk
    have hp : k%2 < 2 := Nat.mod_lt _ (by decide)
    have hfield : 4*b+k%2<stride := by omega
    change payloadAddress d.mem base b k < 2^w ∧ d.mem (payloadAddress d.mem base b k) = cells (b,k)
    by_cases hm : directorySlot k = directorySlot key
    · have haddr : payloadAddress d.mem base b k = 2*stride*(n+1)+payloadLane base b+2*(k%2) := by
        simp [payloadAddress,ptr,hm]
      have hzero : cells (b,k)=0 := by
        by_contra hv
        apply fresh
        apply List.mem_toFinset.mp
        rw [live.2]
        exact Finset.mem_image.mpr ⟨(b,k),Finsupp.mem_support_iff.mpr hv,hm⟩
      rw [haddr,hzero]
      refine ⟨?_,?_⟩
      · unfold payloadLane
        nlinarith only [hc,hfield]
      · rw [big _ (by simp [payloadLane,Nat.add_mod,Nat.mul_assoc]) (by unfold payloadLane; omega)]
        exact zero _ hb _ hp
    · have same : payloadAddress d.mem base b k = payloadAddress c.mem base b k := by
        simp [payloadAddress,ptr,hm]
      rw [same]
      obtain ⟨bound,value⟩ := old b hb k hk
      refine ⟨bound,?_⟩
      rw [big]
      · exact value
      · simp [payloadAddress,pointers,payloadLane,Nat.add_mod,Nat.mul_assoc]
      · unfold payloadAddress payloadLane; omega
  · intro k
    rw [ptr,append_page _ _ _ fresh,hpages]
    split <;> simp [pointers]

private theorem advance {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b) = run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (t : ℕ) :
    run P ω s (t+1) = step P ω (run P ω s t) := Function.iterate_succ_apply' _ _ _

private def SameOutside {w} (c d : Config w) (S : Finset ℕ) : Prop :=
  ∀ a ∉ S, d.mem a = c.mem a

private theorem SameOutside.refl {w} (c : Config w) (S : Finset ℕ) : SameOutside c c S :=
  fun _ _ => rfl

private theorem SameOutside.assign {w} {c d : Config w} {S : Finset ℕ}
    (h : SameOutside c d S) (a : ℕ) (ha : a ∈ S) (v : BitVec w) : SameOutside c (d.assign a v) S := by
  intro i hi
  simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact hi ha : i≠a)] using h i hi

private theorem SameOutside.weaken {w} {c d : Config w} {S T : Finset ℕ} (h : SameOutside c d S)
    (ht : S ⊆ T) : SameOutside c d T := fun i hi => h i (fun q => hi (ht q))

private theorem memory_assign {w} (s : Config w) (i : ℕ) (v : BitVec w) :
    usedCells (s.assign i v) ≤ usedCells s+1 := by
  let S := {j : ℕ | s.mem j ≠ 0}
  have sub : {j : ℕ | (s.assign i v).mem j ≠ 0} ⊆ insert i S := by
    intro j hj
    by_cases h : j=i
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hj)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private theorem jump_space {w} (s : Config w) (pc : ℕ) :
    usedCells {s with pc:=pc} ≤ usedCells s+1 := by
  change usedCells s ≤ usedCells s+1
  simp

private def internalOp : Instr → Prop
  | .one .. | .add .. | .mul .. | .bor .. | .store .. | .bltz .. | .jmp .. | .halt => True
  | _ => False

private theorem members (entry done : ℕ) {inst : Instr} (h : inst ∈ allocatePackedPageBlock entry done) :
    internalOp inst := by
  simp [allocatePackedPageBlock] at h
  repeat first | trivial | rcases h with rfl|h

private theorem internal_step {P : Program} {w} {ω : ℕ → BitVec w} (s : Config w)
    (inst : Instr) (ip : P[s.pc]?=some inst) (allowed : internalOp inst) :
    let v := step P ω s
    v.input=s.input ∧ v.output=s.output ∧ v.coinPos=s.coinPos ∧ usedCells v ≤ usedCells s+1 := by
  cases inst <;> simp only [internalOp] at allowed <;> try contradiction
  all_goals simp only [step,ip]
  all_goals try exact ⟨rfl,rfl,rfl,memory_assign s _ _⟩
  case halt => exact ⟨by trivial,by trivial,by trivial,by simp⟩
  case jmp l => exact ⟨by trivial,by trivial,by trivial,jump_space s l⟩
  case bltz i l =>
    split <;> exact ⟨rfl,rfl,rfl,jump_space s _⟩

private theorem prefix_cost {P : Program} {w entry done} {ω : ℕ → BitVec w} (c : Config w)
    (link : ∀ i < 14, P[entry+i]? = (allocatePackedPageBlock entry done)[i]?) (t : ℕ)
    (inside : ∀ z < t, entry ≤ (run P ω c z).pc ∧ (run P ω c z).pc < entry+14)
    (z : ℕ) (hz : z ≤ t) :
    let d := run P ω c z
    d.input = c.input ∧ d.output = c.output ∧ d.coinPos = c.coinPos ∧
      usedCells d ≤ usedCells c+(z : ℕ∞) := by
  induction z with
  | zero => exact ⟨rfl,rfl,rfl,by simp [run]⟩
  | succ z ih =>
    obtain ⟨inp,out,coin,space⟩ := ih (by omega)
    have ⟨lo,up⟩ := inside z (by omega)
    let off := (run P ω c z).pc-entry
    have ho : off < 14 := by dsimp [off]; omega
    have pc : (run P ω c z).pc=entry+off := by dsimp [off]; omega
    have len : off < (allocatePackedPageBlock entry done).length := ho
    let inst := (allocatePackedPageBlock entry done)[off]
    have ip : P[(run P ω c z).pc]? = some inst := by rw [pc,link off ho,List.getElem?_eq_getElem len]
    have allowed := members entry done (show inst ∈ _ from List.getElem_mem len)
    have effect := internal_step (ω:=ω) (run P ω c z) inst ip allowed
    rw [next]
    refine ⟨effect.1.trans inp,effect.2.1.trans out,effect.2.2.1.trans coin,
      effect.2.2.2.trans ?_⟩
    simpa [add_assoc] using add_le_add_left space 1
open Classical in
private theorem hardware {w entry done E z p stride : ℕ} (hw : 0<w) (P : Program) (ω : ℕ → BitVec w)
    (link : ∀ i<14, P[entry+i]?=(allocatePackedPageBlock entry done)[i]?) (c : Config w)
    (hpc : c.pc=entry) (he : c.mem 12=BitVec.ofNat w E) (hd : c.mem 14=BitVec.ofNat w (2*stride))
    (hz : c.mem 28=BitVec.ofNat w z) (hp : c.mem 30=BitVec.ofNat w p) (old : bankFits E w z) :
    let bucket := directorySlot (c.mem 6).toNat
    let t := if bankFits E w (z+1) then 13 else 7
    (∀ i<t, (run P ω c i).pc=entry+i) ∧
    (if bankFits E w (z+1) then
      let d := run P ω c t
      d.pc=done ∧ d.mem 28=BitVec.ofNat w (z+1) ∧ d.mem 30=BitVec.ofNat w (p+1) ∧
      SameOutside c d (insert bucket allTemps) ∧ d.mem bucket=BitVec.ofNat w (2*stride*(p+1))
    else
      (run P ω c t).pc=entry+13 ∧ (∀ j, run P ω c (t+j) = run P ω c t) ∧
      (∀ j, ¬IsCompleted P (run P ω c j)) ∧ SameOutside c (run P ω c t) smallTemps) := by
  classical
  let bucket := directorySlot (c.mem 6).toNat
  have bOdd : bucket%2=1 := slot_odd _
  have addr : ((c.mem 6) ||| 1).toNat=bucket := by simp [bucket,directorySlot,BitVec.toNat_one hw]
  have wn (n : ℕ) : BitVec.ofNat w n + 1=BitVec.ofNat w (n+1) := BitVec.ofNat_add_ofNat n 1
  have sign := fits_msb hw old
  have f0 := SameOutside.refl c smallTemps
  have op0 : P[entry]?=some (.one 0) := by
    simpa [allocatePackedPageBlock] using link 0 (by decide)
  have op1 : P[entry+1]?=some (.add 2 28 0) := by
    simpa [allocatePackedPageBlock] using link 1 (by decide)
  have op2 : P[entry+2]?=some (.add 4 2 0) := by
    simpa [allocatePackedPageBlock] using link 2 (by decide)
  have op3 : P[entry+3]?=some (.add 8 12 0) := by
    simpa [allocatePackedPageBlock] using link 3 (by decide)
  have op4 : P[entry+4]?=some (.mul 4 4 8) := by
    simpa [allocatePackedPageBlock] using link 4 (by decide)
  have op5 : P[entry+5]?=some (.add 4 4 12) := by
    simpa [allocatePackedPageBlock] using link 5 (by decide)
  have op6 : P[entry+6]?=some (.bltz 4 (entry+13)) := by
    simpa [allocatePackedPageBlock] using link 6 (by decide)
  have op7 : P[entry+7]?=some (.add 28 28 0) := by
    simpa [allocatePackedPageBlock] using link 7 (by decide)
  have op8 : P[entry+8]?=some (.add 30 30 0) := by
    simpa [allocatePackedPageBlock] using link 8 (by decide)
  have op9 : P[entry+9]?=some (.mul 2 30 14) := by
    simpa [allocatePackedPageBlock] using link 9 (by decide)
  have op10 : P[entry+10]?=some (.bor 10 6 0) := by
    simpa [allocatePackedPageBlock] using link 10 (by decide)
  have op11 : P[entry+11]?=some (.store 10 2) := by
    simpa [allocatePackedPageBlock] using link 11 (by decide)
  have op12 : P[entry+12]?=some (.jmp done) := by
    simpa [allocatePackedPageBlock] using link 12 (by decide)
  have op13 : P[entry+13]?=some (.halt) := by
    simpa [allocatePackedPageBlock] using link 13 (by decide)
  let s1 := c.assign 0 (1)
  have p1 : s1.pc=entry+1 := by change c.pc+1=_; rw [hpc]
  have f1 : SameOutside c s1 smallTemps := f0.assign 0 (by simp [smallTemps]) _
  have r1 : run P ω c 1 = s1 := by
    change step P ω c = _
    simp only [step,hpc,op0]
    rfl
  let s2 := s1.assign 2 (BitVec.ofNat w (z+1))
  have p2 : s2.pc=entry+2 := by change s1.pc+1=_; rw [p1]
  have f2 : SameOutside c s2 smallTemps := f1.assign 2 (by simp [smallTemps]) _
  have r2 : run P ω c 2 = s2 := by
    rw [next c 1,r1]
    have v28 : s1.mem 28=c.mem 28 := by simp [s1,Config.assign]
    have v0 : s1.mem 0=1 := by simp [s1,Config.assign]
    simp only [step,p1,op1,v28,v0,hz,wn]
    rfl
  let s3 := s2.assign 4 (BitVec.ofNat w (z+2))
  have p3 : s3.pc=entry+3 := by change s2.pc+1=_; rw [p2]
  have f3 : SameOutside c s3 smallTemps := f2.assign 4 (by simp [smallTemps]) _
  have r3 : run P ω c 3 = s3 := by
    rw [next c 2,r2]
    have v2 : s2.mem 2=BitVec.ofNat w (z+1) := by simp [s2,Config.assign]
    have v0 : s2.mem 0=1 := by simp [s2,s1,Config.assign]
    simp only [step,p2,op2,v2,v0,wn]
    rfl
  let s4 := s3.assign 8 (BitVec.ofNat w (E+1))
  have p4 : s4.pc=entry+4 := by change s3.pc+1=_; rw [p3]
  have f4 : SameOutside c s4 smallTemps := f3.assign 8 (by simp [smallTemps]) _
  have r4 : run P ω c 4 = s4 := by
    rw [next c 3,r3]
    have v12 : s3.mem 12=c.mem 12 := by simp [s3,s2,s1,Config.assign]
    have v0 : s3.mem 0=1 := by simp [s3,s2,s1,Config.assign]
    simp only [step,p3,op3,v12,v0,he,wn]
    rfl
  let s5 := s4.assign 4 (BitVec.ofNat w ((E+1)*(z+2)))
  have p5 : s5.pc=entry+5 := by change s4.pc+1=_; rw [p4]
  have f5 : SameOutside c s5 smallTemps := f4.assign 4 (by simp [smallTemps]) _
  have r5 : run P ω c 5 = s5 := by
    rw [next c 4,r4]
    have v4 : s4.mem 4=BitVec.ofNat w (z+2) := by simp [s4,s3,Config.assign]
    have v8 : s4.mem 8=BitVec.ofNat w (E+1) := by simp [s4,Config.assign]
    simp only [step,p4,op4,v4,v8,BitVec.ofNat_mul_ofNat,Nat.mul_comm (z+2) (E+1)]
    rfl
  let s6 := s5.assign 4 (BitVec.ofNat w (E+(E+1)*(z+2)))
  have p6 : s6.pc=entry+6 := by change s5.pc+1=_; rw [p5]
  have f6 : SameOutside c s6 smallTemps := f5.assign 4 (by simp [smallTemps]) _
  have r6 : run P ω c 6 = s6 := by
    rw [next c 5,r5]
    have v4 : s5.mem 4=BitVec.ofNat w ((E+1)*(z+2)) := by simp [s5,Config.assign]
    have v12 : s5.mem 12=c.mem 12 := by simp [s5,s4,s3,s2,s1,Config.assign]
    simp only [step,p5,op5,v4,v12,he,BitVec.ofNat_add_ofNat,Nat.add_comm ((E+1)*(z+2)) E]
    rfl
  by_cases fit : bankFits E w (z+1)
  · simp only [if_pos fit]
    let s7 := {s6 with pc:=entry+7}
    have p7 : s7.pc=entry+7 := rfl
    have f7 : SameOutside c s7 (insert bucket allTemps) := f6.weaken (by intro a h; simp only [smallTemps,allTemps,Finset.mem_insert,Finset.mem_singleton] at h ⊢; tauto)
    have r7 : run P ω c 7 = s7 := by
      rw [next c 6,r6]
      have v4 : s6.mem 4=BitVec.ofNat w (E+(E+1)*(z+2)) := by simp [s6,Config.assign]
      simp only [step,p6,op6,v4,sign,decide_eq_false_iff_not.mpr (not_not_intro fit),Bool.false_eq_true,if_false]
      rfl
    let s8 := s7.assign 28 (BitVec.ofNat w (z+1))
    have p8 : s8.pc=entry+8 := by change s7.pc+1=_; rw [p7]
    have f8 : SameOutside c s8 (insert bucket allTemps) := f7.assign 28 (by simp [allTemps]) _
    have r8 : run P ω c 8 = s8 := by
      rw [next c 7,r7]
      have v28 : s7.mem 28=c.mem 28 := by simp [s7,s6,s5,s4,s3,s2,s1,Config.assign]
      have v0 : s7.mem 0=1 := by simp [s7,s6,s5,s4,s3,s2,s1,Config.assign]
      simp only [step,p7,op7,v28,v0,hz,wn]
      rfl
    let s9 := s8.assign 30 (BitVec.ofNat w (p+1))
    have p9 : s9.pc=entry+9 := by change s8.pc+1=_; rw [p8]
    have f9 : SameOutside c s9 (insert bucket allTemps) := f8.assign 30 (by simp [allTemps]) _
    have r9 : run P ω c 9 = s9 := by
      rw [next c 8,r8]
      have v30 : s8.mem 30=c.mem 30 := by simp [s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
      have v0 : s8.mem 0=1 := by simp [s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
      simp only [step,p8,op8,v30,v0,hp,wn]
      rfl
    let s10 := s9.assign 2 (BitVec.ofNat w (2*stride*(p+1)))
    have p10 : s10.pc=entry+10 := by change s9.pc+1=_; rw [p9]
    have f10 : SameOutside c s10 (insert bucket allTemps) := f9.assign 2 (by simp [allTemps]) _
    have r10 : run P ω c 10 = s10 := by
      rw [next c 9,r9]
      have v30 : s9.mem 30=BitVec.ofNat w (p+1) := by simp [s9,Config.assign]
      have v14 : s9.mem 14=c.mem 14 := by simp [s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
      simp only [step,p9,op9,v30,v14,hd,BitVec.ofNat_mul_ofNat,Nat.mul_comm (p+1) (2*stride)]
      rfl
    let s11 := s10.assign 10 ((c.mem 6 ||| 1))
    have p11 : s11.pc=entry+11 := by change s10.pc+1=_; rw [p10]
    have f11 : SameOutside c s11 (insert bucket allTemps) := f10.assign 10 (by simp [allTemps]) _
    have r11 : run P ω c 11 = s11 := by
      rw [next c 10,r10]
      have v6 : s10.mem 6=c.mem 6 := by simp [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
      have v0 : s10.mem 0=1 := by simp [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Config.assign]
      simp only [step,p10,op10,v6,v0]
      rfl
    let s12 := s11.assign bucket (BitVec.ofNat w (2*stride*(p+1)))
    have p12 : s12.pc=entry+12 := by change s11.pc+1=_; rw [p11]
    have f12 : SameOutside c s12 (insert bucket allTemps) := f11.assign bucket (by simp [allTemps]) _
    have r12 : run P ω c 12 = s12 := by
      rw [next c 11,r11]
      have v10 : s11.mem 10=(c.mem 6 ||| 1) := by simp [s11,Config.assign]
      have v2 : s11.mem 2=BitVec.ofNat w (2*stride*(p+1)) := by simp [s11,s10,Config.assign]
      simp only [step,p11,op11,v10,v2,addr]
      rfl
    let s13 := {s12 with pc:=done}
    have p13 : s13.pc=done := rfl
    have f13 : SameOutside c s13 (insert bucket allTemps) := f12
    have r13 : run P ω c 13 = s13 := by
      rw [next c 12,r12]
      simp only [step,p12,op12]
      rfl
    have tp : ∀ i<13, (run P ω c i).pc=entry+i := by
      intro i hi; interval_cases i
      · exact hpc
      · rw [r1]; exact p1
      · rw [r2]; exact p2
      · rw [r3]; exact p3
      · rw [r4]; exact p4
      · rw [r5]; exact p5
      · rw [r6]; exact p6
      · rw [r7]
      · rw [r8]; exact p8
      · rw [r9]; exact p9
      · rw [r10]; exact p10
      · rw [r11]; exact p11
      · rw [r12]; exact p12
    refine ⟨tp,?_⟩
    rw [r13]
    exact ⟨p13,by simp [s13,s12,s11,s10,s9,s8,Config.assign,Function.update_of_ne (by omega : 28≠bucket)],
      by simp [s13,s12,s11,s10,s9,Config.assign,Function.update_of_ne (by omega : 30≠bucket)],f13,
      by change s13.mem bucket = _; simp [s13,s12,Config.assign]⟩
  · simp only [if_neg fit]
    let trapped := {s6 with pc:=entry+13}
    have r7 : run P ω c 7=trapped := by
      rw [next c 6,r6]
      have h : s6.mem 4=BitVec.ofNat w (E+(E+1)*(z+2)) := by simp [s6,Config.assign]
      simp only [step,p6,op6,h,sign,decide_eq_true fit,if_true]
      rfl
    have ph : trapped.pc=entry+13 := rfl
    have stall : ∀ j, run P ω c (7+j)=trapped := by
      intro j; induction j with
      | zero => exact r7
      | succ j ih => rw [Nat.add_succ,next,ih]; unfold step; rw [ph,op13]
    have tp : ∀ i<7, (run P ω c i).pc=entry+i := by
      intro i hi; interval_cases i
      · exact hpc
      · rw [r1]; exact p1
      · rw [r2]; exact p2
      · rw [r3]; exact p3
      · rw [r4]; exact p4
      · rw [r5]; exact p5
      · rw [r6]; exact p6
    refine ⟨tp,r7 ▸ ph,fun j => (stall j).trans r7.symm,?_,r7 ▸ f6⟩
    intro j hc
    obtain ⟨⟨a,ha⟩,_⟩ := hc
    by_cases hj : j<7
    · rw [tp j hj] at ha
      interval_cases j <;> simp_all only [Nat.add_zero,Option.some.injEq,reduceCtorEq]
    · have h : run P ω c j=trapped := by simpa [show 7+(j-7)=j by omega] using stall (j-7)
      rw [h,ph,op13] at ha
      cases ha

theorem solution : PackedPageAllocationSpec := by
  classical
  constructor
  · intro w base banks stride pages cells regs aux hstride hlanes b hb p hp
    let row := pages.length+1
    let lane := 4*b+p
    have hl : lane < stride := by dsimp [lane]; omega
    have index : (stride*row+lane)/stride=row := by
      rw [Nat.mul_add_div hstride,Nat.div_eq_of_lt hl,Nat.add_zero]
    have offset : (stride*row+lane)%stride=lane := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
    have haddr : 2*stride*(pages.length+1)+payloadLane base b+2*p =
        2*(base+(stride*row+lane)) := by dsimp [row,lane,payloadLane]; ring
    rw [haddr]
    have bank : lane/4=b := by dsimp [lane]; omega
    have parity : lane%4=p := by dsimp [lane]; omega
    simp [packedPageMemory,index,offset,bank,parity,hb,hp,row]
  intro P entry done link w base banks stride E ω c cells pages
  dsimp only
  intro hw hbase hs hlanes bounds hpc he hd hz hp old live fresh view ptr free
  let z := cells.support.card
  let bucket := directorySlot (c.mem 6).toNat
  let t := if bankFits E w (z+1) then 13 else 7
  obtain ⟨straight,out⟩ := hardware hw P ω link c hpc he hd hz hp old
  refine ⟨straight,?_,?_⟩
  · intro j hj
    have length : t≤13 := by dsimp [t]; split <;> decide
    apply prefix_cost c link t _ j hj
    intro i hi
    rw [straight i hi]
    omega
  · by_cases fit : bankFits E w (z+1)
    · change bankFits E w (cells.support.card+1) at fit
      simp only [if_pos fit] at out ⊢
      obtain ⟨endpc,hz',hp',frame,rec⟩ := out
      have capacity := spaceForNew hw bounds (pages_le live) fit
      obtain ⟨view',ptr'⟩ := allocate_reads (c.mem 6).toNat hbase hs hlanes capacity rfl
        live fresh view ptr free frame rec
      refine ⟨endpc,hz',hp',?_,view',ptr'⟩
      intro a ha
      apply frame
      simp only [allTemps,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
      tauto
    · change ¬bankFits E w (cells.support.card+1) at fit
      simpa only [if_neg fit,smallTemps,SameOutside] using out
