-- Prove2me | solution 1 for DynBrooks.installed_bank_insert_entry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:40.115026+00:00
-- url     : https://prove2.me/submissions/0cb9cfec-dc89-461f-9aa2-03c7748f3431

import Definitions.hex_a9.hex_20.Def_DynBrooks_InstalledInsertEntry

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private def testSize : Program := [.one 0,.add 2 28 0,.add 4 2 0,.add 8 12 0,.mul 4 4 8,.add 4 4 12]
private def branchSize (atPC : ℕ) : Program := [.bltz 4 (atPC+2),.jmp (atPC+3),.halt]

private theorem guardShape (R B e : ℕ) :
    let X := packedLiteral 12 (sharedBankGuard R B)
    (PhysicalBankChanges.guard R B).emit e = X++(testSize++branchSize (e+X.length+6)) := by rfl

private theorem sizeFormula (R B : ℕ) : (PhysicalBankChanges.guard R B).size=(packedLiteral 12 (sharedBankGuard R B)).length+9 := rfl

private def work : Finset ℕ := {0,2,4,8,12}
private theorem testWrites : Writes work testSize := by repeat first | exact writesZero | apply writesCons rfl (by simp [work])

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private theorem cut {P : Program} {e : ℕ} {x y : RelocatableBankBlock} (h : PackedCodeAt P e ((x.seq y).emit e)) :
    PackedCodeAt P e (x.emit e) ∧ PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by
  have H : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := h
  exact ⟨leftCode H,by simpa only [x.length] using rightCode H⟩

private theorem chainCut {P : Program} {e : ℕ} {x : RelocatableBankBlock} {L}
    (h : PackedCodeAt P e ((RelocatableBankBlock.chain (x::L)).emit e)) :
    PackedCodeAt P e (x.emit e) ∧
    PackedCodeAt P (e+x.size) ((RelocatableBankBlock.chain L).emit (e+x.size)) :=
  cut (x:=x) (y:=RelocatableBankBlock.chain L) h

private def ge (R B e : ℕ) := e+(PhysicalBankChanges.guard R B).size
private def ie (R B e : ℕ) := ge R B e+(identify R B).size
private def ce (R B b e : ℕ) := ie R B e+(counterUpdate R b true).size
private def test (R B b : ℕ) := RelocatableBankBlock.zero (row R B) (newArm R B b) (existingArm R B b)

private structure Layout (R B b e done : ℕ) (P : Program) : Prop where
  guardAt : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e)
  idAt : PackedCodeAt P (ge R B e) ((identify R B).emit (ge R B e))
  countAt : PackedCodeAt P (ie R B e) ((counterUpdate R b true).emit (ie R B e))
  testAt : PackedCodeAt P (ce R B b e) ((test R B b).emit (ce R B b e))
  finishAt : PackedCodeAt P (insertJoin R B b e) ((finish R B done).emit (insertJoin R B b e))

private theorem layout {R B b e done : ℕ} {P : Program} (h : PackedCodeAt P e (code R B true b e done)) : Layout R B b e done P := by
  have hd : PackedCodeAt P e (((PhysicalBankChanges.insert R B b).seq (finish R B done)).emit e) := h
  obtain ⟨inserted,finished⟩ := cut hd
  let L := [PhysicalBankChanges.guard R B,identify R B,counterUpdate R b true,test R B b]
  have yes : PackedCodeAt P e ((RelocatableBankBlock.chain L).emit e) := inserted
  obtain ⟨g,rem1⟩ := chainCut (x:=PhysicalBankChanges.guard R B) (L:=[identify R B,counterUpdate R b true,test R B b]) yes
  obtain ⟨id,rem2⟩ := chainCut rem1
  obtain ⟨c,rem3⟩ := chainCut rem2
  obtain ⟨z,_⟩ := chainCut rem3
  have last : e+(PhysicalBankChanges.insert R B b).size=insertJoin R B b e := by
    change e+((PhysicalBankChanges.guard R B).size+((identify R B).size+((counterUpdate R b true).size+((3+(2+(existingArm R B b).size+(newArm R B b).size))+0))))=_
    unfold insertJoin newEntry existingEntry; omega
  rw [last] at finished
  exact ⟨g,id,c,z,finished⟩

private theorem guardRanges {w} {P : Program} (ω : ℕ → BitVec w) (s : Config w)
    (R B e : ℕ) (pc : s.pc=e) (link : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e)) :
    ∀ u<(packedLiteral 12 (sharedBankGuard R B)).length+8, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<ge R B e := by
  let L := packedLiteral 12 (sharedBankGuard R B)
  let d := run P ω s L.length
  have has : PackedCodeAt P e (L++(testSize++branchSize (e+L.length+6))) := guardShape R B e ▸ link
  have left := leftCode has
  have rest := rightCode has
  have mid := (straight ω s left pc (literalWrites 12 (sharedBankGuard R B)) L.length le_rfl).1
  have pcBefore (u : ℕ) (hu : u ≤ L.length+6) : (run P ω s u).pc=e+u := by
    by_cases h : u ≤ L.length
    · exact (straight ω s left pc (literalWrites _ _) u h).1
    · let j := u-L.length
      have split : u=L.length+j := by dsimp [j]; omega
      have small : j ≤ 6 := by omega
      rw [split,forward]
      simpa only [Nat.add_assoc] using (straight ω d (leftCode rest) mid testWrites j small).1
  have first : P[e+L.length+6]?=some (.bltz 4 (e+L.length+6+2)) := by
    simpa [branchSize,testSize,Nat.add_assoc] using rightCode rest 0 (by simp [branchSize])
  intro u hu; change u<L.length+8 at hu
  have large : ge R B e=e+(L.length+9) := by unfold ge; rw [sizeFormula]
  rw [large]
  by_cases h : u ≤ L.length+6
  · rw [pcBefore u h]; omega
  · have eq : u=(L.length+6)+1 := by omega
    rw [eq,next]
    let t := run P ω s (L.length+6)
    have p : t.pc=e+L.length+6 := by simpa only [Nat.add_assoc] using pcBefore (L.length+6) le_rfl
    change e ≤ (step P ω t).pc ∧ (step P ω t).pc<_
    simp only [step,p,first]
    split <;> dsimp only <;> omega
private def temps (R B b : ℕ) : Finset ℕ := {0,2,4,8,12,14,18,28,packedCountReg R b,row R B,bucket R B}

private theorem fillPrepared {w R B b : ℕ} (hm : SharedBankStorageSpec) (s d : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem) (hb : b<B)
    (r : d.mem (row R B)=BitVec.ofNat w (pageNumber st.pages (directorySlot (s.mem 6).toNat)))
    (q : (d.mem (bucket R B)).toNat=directorySlot (s.mem 6).toNat)
    (n : d.mem 28=BitVec.ofNat w (cells.update (b,(s.mem 6).toNat) (s.mem 10)).support.card)
    (counts : ∀ a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation (cells.update (b,(s.mem 6).toNat) (s.mem 10)) a))
    (frame : ∀ a,a∉temps R B b → d.mem a=s.mem a) : InsertPrepared R B b s d cells st := by
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let A := packedPageField base stride
  let count := packedCountReg R b
  let rowReg := row R B
  let bucketReg := bucket R B
  have countRange : 32 ≤ count ∧ count<2*base := by dsimp [count,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have rbig : 32 ≤ rowReg := highField
  have qbig : 32 ≤ bucketReg := highField
  have re : rowReg%2=0 := evenField _ _ _ _
  have qe : bucketReg%2=0 := evenField _ _ _ _
  have ceven : count%2=0 := by simp [count,packedCountReg,packedCoreReg]
  have ok (a : ℕ) (lo : 30 ≤ a) (nC : a≠count) (nR : a≠rowReg) (nQ : a≠bucketReg) : a∉temps R B b := by
    change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have source (a : ℕ) (n0 : a≠0) (n2 : a≠2) (n4 : a≠4) (n8 : a≠8) (n12 : a≠12) (n14 : a≠14)
      (n18 : a≠18) (n28 : a≠28) (lo : a<32) : d.mem a=s.mem a := by
    apply frame; change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have od (a : ℕ) (h : a%2=1) : d.mem a=s.mem a := by
    apply frame; change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have sizeRow : 2<stride ∧ 3<stride := by dsimp [stride,sharedBankStride]; omega
  have goodField (j g : ℕ) (hg : g<stride) (otherR : ¬(j=0 ∧ g=2)) (otherQ : ¬(j=0 ∧ g=3)) : d.mem (A j g)=s.mem (A j g) := by
    have low : 2*base ≤ A j g := by dsimp [A,packedPageField]; omega
    apply frame
    apply ok _ (by omega) (by omega)
    · exact fun eq => otherR ((sameField hg sizeRow.1).mp eq)
    · exact fun eq => otherQ ((sameField hg sizeRow.2).mp eq)
  have old := (hm.2.2 R B w ⟨s,cells⟩ s st).1
  have view : BankPayloadView base B d cells := by
    intro a ha k hk
    have value := old a ha k hk
    have dir (t : ℕ) : (s.mem (directorySlot t)).toNat=2*stride*pageNumber st.pages (directorySlot t) := st.directory _ (slot_odd t)
    have fd := payloadField (base:=base) s.mem st.pages dir a k
    have identical : payloadAddress d.mem base a k=payloadAddress s.mem base a k := by simp only [payloadAddress,od _ (slot_odd _)]
    have gf : 4*a+k%2<stride := by dsimp [stride,sharedBankStride]; omega
    have changeWord : d.mem (payloadAddress s.mem base a k)=s.mem (payloadAddress s.mem base a k) := by
      rw [fd]; exact goodField _ _ gf (by omega) (by omega)
    dsimp only; rw [identical,changeWord]; exact value
  refine ⟨source 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    source 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    r,q,n,source 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    counts,view,od,?_,frame⟩
  intro j hj g hg; exact goodField j g hg (by omega) (by omega)

private theorem addRange {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (e a b x y : ℕ)
    (one : ∀u<a,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+x)
    (two : ∀u<b,e+x ≤ (run P ω (run P ω s a) u).pc ∧ (run P ω (run P ω s a) u).pc<e+x+y) :
    ∀u<a+b,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(x+y) := by
  intro u hu; by_cases h : u<a
  · obtain ⟨lo,up⟩ := one u h; exact ⟨lo,by omega⟩
  · let j := u-a; have uj : u=a+j := by dsimp [j]; omega
    have small : j<b := by omega
    rw [uj,forward]; obtain ⟨lo,up⟩ := two j small; exact ⟨by omega,by omega⟩
theorem solution (hguard : InstalledBankGuardSpec) (hmeta : InstalledBankMetadataSpec)
    (hbranch : InstalledBankBranchesSpec) (hstorage : SharedBankStorageSpec) (hplan : SharedBankWritePlanSpec) :
    InstalledInsertEntrySpec := by
  intro R B b e done w P ω s cells st
  dsimp only; intro hw hb pc code old nonzero cap
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let after := cells.update (b,k) v
  let t0 := (packedLiteral 12 (sharedBankGuard R B)).length+8
  let t1 := (identify R B).size
  let t2 := (counterUpdate R b true).size
  let s0 := run P ω s t0
  let s1 := run P ω s0 t1
  let s2 := run P ω s1 t2
  let s3 := run P ω s2 4
  let r := row R B
  let u := bucket R B
  let c := packedCountReg R b
  let base := sharedBankBase R B
  have layout := layout code
  have plan := hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)
  have old' : cells (b,k)=0 := old
  have nonzero' : v≠0 := nonzero
  have population : after.support.card=cells.support.card+1 := by simpa only [after,old',if_pos rfl,if_neg nonzero',if_true] using plan.1
  have counts (a : ℕ) : bankPopulation after a=if a=b then bankPopulation cells a+1 else bankPopulation cells a := by
    simpa only [after,old',if_pos rfl,if_neg nonzero',if_true] using plan.2.1 a
  have good : bankFits (sharedBankGuard R B) w (cells.support.card+1) := population ▸ cap
  have guardRun := hguard.1 P e R B layout.guardAt w cells.support.card ω s (by omega) pc st.sizeWord st.capacity
  dsimp only at guardRun; rw [if_pos good,if_pos good] at guardRun
  have pc0 : s0.pc=ge R B e := guardRun.2.2
  have fr0 : ∀ a,a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → s0.mem a=s.mem a := (guardRun.2.1 t0 le_rfl).2.2.2.1
  have key0 : s0.mem 6=s.mem 6 := fr0 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have odd := slot_odd k
  have directory : (s0.mem (directorySlot (s0.mem 6).toNat)).toNat=
      2*sharedBankStride B*pageNumber st.pages (directorySlot (s0.mem 6).toNat) := by
    rw [key0]; change (s0.mem q).toNat=_
    rw [fr0 q (by omega) (by omega) (by omega) (by omega) (by omega)]; exact st.directory q odd
  have nFit : bankFits (sharedBankGuard R B) w st.pages.length := by
    have nd := st.live.1
    have np : st.pages.length ≤ cells.support.card := by
      have card := congrArg Finset.card st.live.2
      rw [List.toFinset_card_of_nodup nd] at card
      exact card.trans_le Finset.card_image_le
    have bound := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show st.pages.length+1 ≤ cells.support.card+1 by omega)
    have cap0 := st.capacity; unfold bankFits at cap0 ⊢; omega
  have idRun := hmeta.1 R B (ge R B e) w P ω s0 st.pages (by omega) pc0 layout.idAt nFit directory
  dsimp only at idRun; rw [key0] at idRun
  obtain ⟨bucket1,row1,fr1,pcId⟩ := idRun
  have pc1 : s1.pc=ie R B e := pcId t1 le_rfl
  have countRun := hmeta.2.1 R b (ie R B e) w true P ω s1 pc1 layout.countAt
  obtain ⟨size2,count2,fr2,pcCount⟩ := countRun
  have pc2 : s2.pc=ce R B b e := pcCount t2 le_rfl
  have crange : 32 ≤ c ∧ c<2*base := by dsimp [c,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have rlarge : 2*base ≤ r := by dsimp [r,row,packedPageField,base]; omega
  have ularge : 2*base ≤ u := by dsimp [u,bucket,packedPageField,base]; omega
  have zrun := hbranch.2 P (ce R B b e) r (newArm R B b) (existingArm R B b) w ω s2 (by omega)
    (by omega) pc2 layout.testAt
  obtain ⟨placements,zpc,zfr,zlabels⟩ := zrun
  have coord1 : ((s1.mem r).toNat)=pageNumber st.pages q := row1
  have r2 : s2.mem r=s1.mem r := fr2 _ (by omega) (by omega) (by omega)
  have r3 : s3.mem r=s1.mem r := (zfr _ (by omega) (by omega)).trans r2
  have u3 : s3.mem u=s1.mem u := (zfr _ (by omega) (by omega)).trans (fr2 _ (by omega) (by omega) (by omega))
  have undo (a : ℕ) (h0 : a≠0) (h2 : a≠2) (h4 : a≠4) (h8 : a≠8) (h12 : a≠12)
      (h14 : a≠14) (h18 : a≠18) (hr : a≠r) (hq : a≠u) : s1.mem a=s.mem a :=
    (fr1 a h0 h14 h18 hr hq).trans (fr0 a h0 h2 h4 h8 h12)
  have allfr (a : ℕ) (ha : a∉temps R B b) : s3.mem a=s.mem a := by
    change a∉({0,2,4,8,12,14,18,28,c,r,u}:Finset ℕ) at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    exact (zfr a (by omega) (by omega)).trans ((fr2 a (by omega) (by omega) (by omega)).trans
      (undo a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have finalSize : s3.mem 28=BitVec.ofNat w after.support.card := by
    have orig := undo 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    have native : s2.mem 28=s1.mem 28+1 := size2
    rw [show s3.mem 28=s2.mem 28 from zfr _ (by decide) (by decide),native,orig,st.sizeWord,population]
    exact BitVec.ofNat_add_ofNat _ 1
  have finalCount (a : ℕ) (ha : a<B) : s3.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation after a) := by
    let x := packedCountReg R a
    have xl : 32 ≤ x ∧ x<2*base := by dsimp [x,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
    have orig : s1.mem x=BitVec.ofNat w (bankPopulation cells a) :=
      (undo x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (st.counts a ha)
    change s3.mem x=_
    rw [show s3.mem x=s2.mem x from zfr _ (by omega) (by omega),counts]
    by_cases same : a=b
    · subst a
      rw [if_pos rfl,show s2.mem x=s1.mem x+1 from count2,orig]; exact BitVec.ofNat_add_ofNat _ 1
    · have off : x≠c := by dsimp [x,c,packedCountReg,packedCoreReg]; omega
      rw [if_neg same,show s2.mem x=s1.mem x from fr2 _ (by omega) (by omega) off]; exact orig
  have rowWord : s3.mem r=BitVec.ofNat w (pageNumber st.pages q) := by
    rw [r3]; apply BitVec.eq_of_toNat_eq
    rw [←coord1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (s1.mem r).isLt]
  have entryState := fillPrepared hstorage s s3 cells st hb rowWord ((congrArg BitVec.toNat u3).trans bucket1)
    finalSize finalCount allfr
  have address : ce R B b e+3+1=existingEntry R B b e := by unfold ce ie ge existingEntry; omega
  have addressY : ce R B b e+3+1+(existingArm R B b).size+1=newEntry R B b e := by rw [address]; rfl
  have place : PackedCodeAt P (existingEntry R B b e) ((existingArm R B b).emit (existingEntry R B b e)) ∧
      P[existingEntry R B b e+(existingArm R B b).size]?=some (.jmp (insertJoin R B b e)) ∧
      PackedCodeAt P (newEntry R B b e) ((newArm R B b).emit (newEntry R B b e)) := by
    unfold BankBranchLabels at placements
    rw [address] at placements; exact placements
  have label : s3.pc=(if q∈st.pages then existingEntry R B b e else newEntry R B b e) := by
    change (run P ω s2 4).pc=_; rw [zpc,addressY,address]
    by_cases present : q∈st.pages
    · have nz : s2.mem r≠0 := by
        intro z; have zz := congrArg BitVec.toNat (r2.symm.trans z)
        simp only [coord1,pageNumber,if_pos present] at zz; simp at zz
      rw [if_neg nz,if_pos present]
    · have zero : s2.mem r=0 := by
        rw [r2]; apply BitVec.eq_of_toNat_eq; simpa [pageNumber,present] using coord1
      rw [if_pos zero,if_neg present]
  refine ⟨place.1,place.2.1,place.2.2,layout.finishAt,t0+t1+t2+4,?_,?_,?_,?_⟩
  · have g := sizeFormula R B; dsimp only [t0,t1,t2]; omega
  · rw [forward,forward,forward]; exact label
  · rw [forward,forward,forward]; exact entryState
  · intro j hj
    have lim : existingEntry R B b e=ge R B e+t1+t2+4 := rfl
    by_cases first : j<t0
    · obtain ⟨lo,up⟩ := guardRanges ω s R B e pc layout.guardAt j first
      rw [lim]; exact ⟨lo,by omega⟩
    · let j1 := j-t0
      have split1 : j=t0+j1 := by dsimp [j1]; omega
      rw [split1,forward]; change e ≤ (run P ω s0 j1).pc ∧ _; rw [lim]
      by_cases second : j1<t1
      · rw [pcId j1 (by omega)]; unfold ge; omega
      · let j2 := j1-t1
        have split2 : j1=t1+j2 := by dsimp [j2]; omega
        rw [split2,forward]; change e ≤ (run P ω s1 j2).pc ∧ _
        by_cases third : j2<t2
        · rw [pcCount j2 (by omega)]; unfold ie ge; omega
        · let j3 := j2-t2
          have split3 : j2=t2+j3 := by dsimp [j3]; omega
          have small : j3<4 := by omega
          rw [split3,forward]; change e ≤ (run P ω s2 j3).pc ∧ _
          rw [zlabels j3 small]; unfold ce ie ge; omega
