-- Prove2me | solution 1 for DynBrooks.installed_fresh_bank_page
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:24:35.554313+00:00
-- url     : https://prove2.me/submissions/13d1fdfa-5fd7-488c-b9a0-95edc1e1b9fe

import Definitions.hex_c1.hex_78.Def_DynBrooks_InstalledNewPage

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private def headOps (R B : ℕ) : List BankWordAction :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  [.one 0,.add 30 30 0,.copy (row R B) 30,.literal 14 (2*stride),.mul 18 30 14,.store (bucket R B) 18,
   .literal 4 (packedPageField base stride 0 (4*B)),.add 4 4 18,.store 4 (bucket R B),
   .literal 4 (packedPageField base stride 0 2),.add 4 4 18,.one 0,.sub 2 0 0,.sub 2 2 0,.literal 12 8]

private def tile : List BankWordAction := [.store 4 2,.add 4 4 12]
private def paint : ℕ → List BankWordAction | 0 => [] | n+1 => tile++paint n
private def allocationOps (R B : ℕ) : List BankWordAction := headOps R B++paint B

private theorem paintCode (xs : List ℕ) : ∀e,
    (RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit e=
      BankWordAction.code (paint xs.length) := by
  induction xs with
  | nil => intro e; rfl
  | cons a xs ih =>
    intro e
    change [.store 4 2,.add 4 4 12]++(RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit (e+2)=BankWordAction.code (tile++paint xs.length)
    rw [ih]
    simp only [BankWordAction.code,List.flatMap_append]; rfl

private theorem shape (R B e : ℕ) : (allocate R B).emit e=BankWordAction.code (allocationOps R B) := by
  have chunks (site : ℕ) : (RelocatableBankBlock.allBanks B (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12])).emit site=
      BankWordAction.code (paint B) := by unfold RelocatableBankBlock.allBanks; simpa only [List.length_range] using paintCode (List.range B) site
  simp only [allocate,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq]
  rw [chunks]
  simp only [RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil,allocationOps,headOps,
    BankWordAction.code,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,BankWordAction.emit,List.append_assoc]
  rfl

private theorem valid (R B : ℕ) : ∀op∈allocationOps R B,op.valid := by
  have head : ∀ op∈headOps R B,op.valid := by
    intro op h
    simp only [headOps,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [BankWordAction.valid]
  have rest (l : ℕ) : ∀ op∈paint l,op.valid := by
    induction l with
    | zero => simp [paint]
    | succ l ih =>
      intro op mem
      cases List.mem_append.mp mem with
      | inr h => exact ih _ h
      | inl h => simp only [tile,List.mem_cons,List.mem_nil_iff,or_false] at h; rcases h with rfl|rfl <;> simp [BankWordAction.valid]
  intro op mem
  exact (List.mem_append.mp mem).elim (head op) (rest B op)

private theorem paintExec {w : ℕ} (start : ℕ) (large : 32 ≤ start) (v : BitVec w) (count : ℕ) :
    ∀ (i : ℕ) (m : ℕ → BitVec w), m 4=BitVec.ofNat w (start+8*i) → m 2=v → m 12=BitVec.ofNat w 8 →
    (∀j<count,start+8*(i+j)<2^w) →
    let d := BankWordAction.execute (paint count) m
    (∀j<count,d (start+8*(i+j))=v) ∧ (∀a,a≠4 → (∀j<count,a≠start+8*(i+j)) → d a=m a) := by
  induction count with
  | zero =>
    intro i m _ _ _ _
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩
  | succ n ih =>
    intro i m ptr val stepSize bounds
    let pos := start+8*i
    let off := start+8*(i+1)
    let m0 := Function.update m pos v
    let m1 := Function.update m0 4 (BitVec.ofNat w off)
    have fits : pos<2^w := by simpa [pos] using bounds 0 (by omega)
    have big : 32 ≤ pos := by dsimp [pos]; omega
    have pointer : (m 4).toNat=pos := by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    have tileRun : BankWordAction.execute tile m=m1 := by
      have first : (BankWordAction.store 4 2).applyMem m=m0 := by change Function.update m (m 4).toNat (m 2)=_; rw [pointer,val]
      change (BankWordAction.add 4 4 12).applyMem ((BankWordAction.store 4 2).applyMem m)=_
      rw [first]
      change Function.update m0 4 (m0 4+m0 12)=_
      have p4 : m0 4=m 4 := Function.update_of_ne (by omega : 4≠pos) _ _
      have p12 : m0 12=m 12 := Function.update_of_ne (by omega : 12≠pos) _ _
      rw [p4,p12,ptr,stepSize,BitVec.ofNat_add_ofNat]
      have addr : start+8*i+8=off := by dsimp [off]; omega
      rw [addr]
    have m4 : m1 4=BitVec.ofNat w off := Function.update_self ..
    have m2 : m1 2=v := by simpa [m1,m0,Function.update_of_ne (by omega : 2≠pos)] using val
    have m12 : m1 12=BitVec.ofNat w 8 := by simpa [m1,m0,Function.update_of_ne (by omega : 12≠pos)] using stepSize
    have bnd (j : ℕ) (hj : j<n) : start+8*(i+1+j)<2^w := by
      have := bounds (j+1) (by omega); omega
    have tail := ih (i+1) m1 m4 m2 m12 bnd
    have all : BankWordAction.execute (paint (n+1)) m=BankWordAction.execute (paint n) m1 := by
      change List.foldl _ m (tile++paint n)=_; rw [List.foldl_append]; exact congrArg (BankWordAction.execute (paint n)) tileRun
    dsimp only; rw [all]
    constructor
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,tail.2 _ (by omega) (by intro j hj; omega)]
        change m1 pos=v; simp [m1,m0,Function.update_of_ne (by omega : pos≠4)]
      | succ j =>
        have eq : i+(j+1)=i+1+j := by omega
        rw [eq]; exact tail.1 j (by omega)
    · intro a a4 diff
      have aPos : a≠pos := by simpa [pos] using diff 0 (by omega)
      have off' (j : ℕ) (hj : j<n) : a≠start+8*(i+1+j) := by
        have := diff (j+1) (by omega); omega
      rw [tail.2 a a4 off']
      simp [m1,m0,Function.update_of_ne a4,Function.update_of_ne aPos]
private theorem headEffect {w : ℕ} (R B n : ℕ) (mem : ℕ → BitVec w) (hb : 0<B)
    (count : mem 30=BitVec.ofNat w n) (odd : (mem (bucket R B)).toNat%2=1)
    (fit : bankFits (sharedBankGuard R B) w (n+1)) :
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let d := BankWordAction.execute (headOps R B) mem
    let q := (mem (bucket R B)).toNat
    d 30=BitVec.ofNat w (n+1) ∧ d (row R B)=BitVec.ofNat w (n+1) ∧
    (d q).toNat=2*sharedBankStride B*(n+1) ∧ d (F (n+1) (4*B))=mem (bucket R B) ∧
    d 4=BitVec.ofNat w (F (n+1) 2) ∧ d 2= ~~~(0 : BitVec w) ∧ d 12=BitVec.ofNat w 8 ∧
    ∀ a, a∉({0,2,4,12,14,18,30,row R B,q,F (n+1) (4*B)} : Finset ℕ) → d a=mem a := by
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let r := row R B
  let b := bucket R B
  let q := (mem b).toNat
  let H := F (n+1) (4*B)
  let A := F (n+1) 2
  let oh := F 0 (4*B)
  let oa := F 0 2
  let h := 2*stride
  let p := 2*stride*(n+1)
  have fH : 4*B<stride := by dsimp [stride,sharedBankStride]; omega
  have f2 : 2<stride := by dsimp [stride,sharedBankStride]; omega
  have hFit : H<2^w := fieldBound fit (by omega) fH
  have aFit : A<2^w := fieldBound fit (by omega) f2
  have deltaFits : p<2^w := by
    have le : p ≤ H := by dsimp [p,H,F,packedPageField]; nlinarith only [Nat.zero_le base,Nat.zero_le B]
    omega
  have adjH : oh+p=H := by dsimp [oh,p,H,F,packedPageField]; ring
  have adjA : oa+p=A := by dsimp [oa,p,A,F,packedPageField]; ring
  have big (j g : ℕ) : 32 ≤ F j g := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  have even (j g : ℕ) : F j g%2=0 := by simp [F,packedPageField]
  have rbig : 32 ≤ r := big 0 2
  have bbig : 32 ≤ b := big 0 3
  have hbig : 32 ≤ H := big _ _
  have re : r%2=0 := even 0 2
  have be : b%2=0 := even 0 3
  have he : H%2=0 := even _ _
  have qo : q%2=1 := odd
  have rb : r≠b := by dsimp [r,b,row,bucket,packedPageField]; omega
  have hbr : r<H ∧ b<H := by
    have mul := Nat.le_mul_of_pos_right stride (show 0<n+1 by omega)
    dsimp [r,b,row,bucket,H,F,packedPageField,base,stride,sharedBankStride] at *; omega
  have nadd : BitVec.ofNat w n + 1=BitVec.ofNat w (n+1) := BitVec.ofNat_add_ofNat _ 1
  have product : BitVec.ofNat w (n+1)*BitVec.ofNat w h=BitVec.ofNat w p := by
    rw [BitVec.ofNat_mul_ofNat]; congr 1; dsimp [h,p]; ring
  have hv : BitVec.ofNat w oh+BitVec.ofNat w p=BitVec.ofNat w H := by rw [BitVec.ofNat_add_ofNat,adjH]
  have av : BitVec.ofNat w oa+BitVec.ofNat w p=BitVec.ofNat w A := by rw [BitVec.ofNat_add_ofNat,adjA]
  have minus : (0 : BitVec w)-1= ~~~(0 : BitVec w) := by simp [BitVec.neg_one_eq_allOnes]
  let m1 := Function.update mem 0 (1)
  have a1 : (BankWordAction.one 0).applyMem mem=m1 := by
    rfl
  have read2_30 : m1 30 = BitVec.ofNat w n := by
    simp only [m1,Function.update_of_ne (show 30≠0 by omega),count]
  have read2_0 : m1 0 = 1 := by
    simp only [m1,Function.update_self]
  let m2 := Function.update m1 30 (BitVec.ofNat w (n+1))
  have a2 : (BankWordAction.add 30 30 0).applyMem m1=m2 := by
    simp only [BankWordAction.applyMem,read2_30,read2_0,nadd]
    rfl
  have read3_30 : m2 30 = BitVec.ofNat w (n+1) := by
    simp only [m2,Function.update_self]
  let m3 := Function.update m2 r (BitVec.ofNat w (n+1))
  have a3 : (BankWordAction.copy r 30).applyMem m2=m3 := by
    simp only [BankWordAction.applyMem,read3_30]
    rfl
  let m4 := Function.update m3 0 (1)
  let m5 := Function.update m4 14 (BitVec.ofNat w h)
  have a4 : (BankWordAction.literal 14 h).applyMem m3=m5 := by
    rfl
  have read5_30 : m5 30 = BitVec.ofNat w (n+1) := by
    simp only [m5,Function.update_of_ne (show 30≠14 by omega),m4,Function.update_of_ne (show 30≠0 by omega),m3,Function.update_of_ne (show 30≠r by omega),m2,Function.update_self]
  have read5_14 : m5 14 = BitVec.ofNat w h := by
    simp only [m5,Function.update_self]
  let m6 := Function.update m5 18 (BitVec.ofNat w p)
  have a5 : (BankWordAction.mul 18 30 14).applyMem m5=m6 := by
    simp only [BankWordAction.applyMem,read5_30,read5_14,product]
    rfl
  have read6_b : m6 b = mem b := by
    simp only [m6,Function.update_of_ne (show b≠18 by omega),m5,Function.update_of_ne (show b≠14 by omega),m4,Function.update_of_ne (show b≠0 by omega),m3,Function.update_of_ne (show b≠r by omega),m2,Function.update_of_ne (show b≠30 by omega),m1]
  have read6_18 : m6 18 = BitVec.ofNat w p := by
    simp only [m6,Function.update_self]
  let m7 := Function.update m6 q (BitVec.ofNat w p)
  have a6 : (BankWordAction.store b 18).applyMem m6=m7 := by
    simp only [BankWordAction.applyMem,read6_b,read6_18]
    rfl
  let m8 := Function.update m7 0 (1)
  let m9 := Function.update m8 4 (BitVec.ofNat w oh)
  have a7 : (BankWordAction.literal 4 oh).applyMem m7=m9 := by
    rfl
  have read8_4 : m9 4 = BitVec.ofNat w oh := by
    simp only [m9,Function.update_self]
  have read8_18 : m9 18 = BitVec.ofNat w p := by
    simp only [m9,Function.update_of_ne (show 18≠4 by omega),m8,Function.update_of_ne (show 18≠0 by omega),m7,Function.update_of_ne (show 18≠q by omega),m6,Function.update_self]
  let m10 := Function.update m9 4 (BitVec.ofNat w H)
  have a8 : (BankWordAction.add 4 4 18).applyMem m9=m10 := by
    simp only [BankWordAction.applyMem,read8_4,read8_18,hv]
    rfl
  have read9_4 : m10 4 = BitVec.ofNat w H := by
    simp only [m10,Function.update_self]
  have read9_b : m10 b = mem b := by
    simp only [m10,Function.update_of_ne (show b≠4 by omega),m9,m8,Function.update_of_ne (show b≠0 by omega),m7,Function.update_of_ne (show b≠q by omega),m6,Function.update_of_ne (show b≠18 by omega),m5,Function.update_of_ne (show b≠14 by omega),m4,m3,Function.update_of_ne (show b≠r by omega),m2,Function.update_of_ne (show b≠30 by omega),m1]
  let m11 := Function.update m10 H (mem b)
  have a9 : (BankWordAction.store 4 b).applyMem m10=m11 := by
    simp only [BankWordAction.applyMem,read9_4,read9_b,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hFit]
    rfl
  let m12 := Function.update m11 0 (1)
  let m13 := Function.update m12 4 (BitVec.ofNat w oa)
  have a10 : (BankWordAction.literal 4 oa).applyMem m11=m13 := by
    rfl
  have read11_4 : m13 4 = BitVec.ofNat w oa := by
    simp only [m13,Function.update_self]
  have read11_18 : m13 18 = BitVec.ofNat w p := by
    simp only [m13,Function.update_of_ne (show 18≠4 by omega),m12,Function.update_of_ne (show 18≠0 by omega),m11,Function.update_of_ne (show 18≠H by omega),m10,m9,m8,m7,Function.update_of_ne (show 18≠q by omega),m6,Function.update_self]
  let m14 := Function.update m13 4 (BitVec.ofNat w A)
  have a11 : (BankWordAction.add 4 4 18).applyMem m13=m14 := by
    simp only [BankWordAction.applyMem,read11_4,read11_18,av]
    rfl
  let m15 := Function.update m14 0 (1)
  have a12 : (BankWordAction.one 0).applyMem m14=m15 := by
    rfl
  have read13_0 : m15 0 = 1 := by
    simp only [m15,Function.update_self]
  let m16 := Function.update m15 2 (0)
  have a13 : (BankWordAction.sub 2 0 0).applyMem m15=m16 := by
    simp only [BankWordAction.applyMem,read13_0,BitVec.sub_self]
    rfl
  have read14_2 : m16 2 = 0 := by
    simp only [m16,Function.update_self]
  have read14_0 : m16 0 = 1 := by
    simp only [m16,Function.update_of_ne (show 0≠2 by omega),m15,Function.update_self]
  let m17 := Function.update m16 2 (~~~(0:BitVec w))
  have a14 : (BankWordAction.sub 2 2 0).applyMem m16=m17 := by
    simp only [BankWordAction.applyMem,read14_2,read14_0,minus]
    rfl
  let m18 := Function.update m17 0 (1)
  let m19 := Function.update m18 12 (BitVec.ofNat w 8)
  have a15 : (BankWordAction.literal 12 8).applyMem m17=m19 := by
    rfl
  have result : BankWordAction.execute (headOps R B) mem=m19 := by
    change BankWordAction.execute [
      .one 0,.add 30 30 0,.copy r 30,.literal 14 h,.mul 18 30 14,.store b 18,.literal 4 oh,.add 4 4 18,.store 4 b,.literal 4 oa,.add 4 4 18,.one 0,.sub 2 0 0,.sub 2 2 0,.literal 12 8] mem=_
    simp only [BankWordAction.execute,List.foldl_cons,List.foldl_nil,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15]
  dsimp only; rw [result]
  have readEnd_30 : m19 30 = BitVec.ofNat w (n+1) := by
    simp only [m19,Function.update_of_ne (show 30≠12 by omega),m18,Function.update_of_ne (show 30≠0 by omega),m17,Function.update_of_ne (show 30≠2 by omega),m16,m15,m14,Function.update_of_ne (show 30≠4 by omega),m13,m12,m11,Function.update_of_ne (show 30≠H by omega),m10,m9,m8,m7,Function.update_of_ne (show 30≠q by omega),m6,Function.update_of_ne (show 30≠18 by omega),m5,Function.update_of_ne (show 30≠14 by omega),m4,m3,Function.update_of_ne (show 30≠r by omega),m2,Function.update_self]
  have readEnd_r : m19 r = BitVec.ofNat w (n+1) := by
    simp only [m19,Function.update_of_ne (show r≠12 by omega),m18,Function.update_of_ne (show r≠0 by omega),m17,Function.update_of_ne (show r≠2 by omega),m16,m15,m14,Function.update_of_ne (show r≠4 by omega),m13,m12,m11,Function.update_of_ne (show r≠H by omega),m10,m9,m8,m7,Function.update_of_ne (show r≠q by omega),m6,Function.update_of_ne (show r≠18 by omega),m5,Function.update_of_ne (show r≠14 by omega),m4,m3,Function.update_self]
  have readEnd_q : m19 q = BitVec.ofNat w p := by
    simp only [m19,Function.update_of_ne (show q≠12 by omega),m18,Function.update_of_ne (show q≠0 by omega),m17,Function.update_of_ne (show q≠2 by omega),m16,m15,m14,Function.update_of_ne (show q≠4 by omega),m13,m12,m11,Function.update_of_ne (show q≠H by omega),m10,m9,m8,m7,Function.update_self]
  have readEnd_H : m19 H = mem b := by
    simp only [m19,Function.update_of_ne (show H≠12 by omega),m18,Function.update_of_ne (show H≠0 by omega),m17,Function.update_of_ne (show H≠2 by omega),m16,m15,m14,Function.update_of_ne (show H≠4 by omega),m13,m12,m11,Function.update_self]
  have readEnd_4 : m19 4 = BitVec.ofNat w A := by
    simp only [m19,Function.update_of_ne (show 4≠12 by omega),m18,Function.update_of_ne (show 4≠0 by omega),m17,Function.update_of_ne (show 4≠2 by omega),m16,m15,m14,Function.update_self]
  have readEnd_2 : m19 2 = ~~~(0:BitVec w) := by
    simp only [m19,Function.update_of_ne (show 2≠12 by omega),m18,Function.update_of_ne (show 2≠0 by omega),m17,Function.update_self]
  have readEnd_12 : m19 12 = BitVec.ofNat w 8 := by
    simp only [m19,Function.update_self]
  refine ⟨readEnd_30,readEnd_r,?_, readEnd_H,readEnd_4,readEnd_2,readEnd_12,?_⟩
  · change (m19 q).toNat=p; rw [readEnd_q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt deltaFits]
  · intro j hj; change j∉({0,2,4,12,14,18,30,r,q,H}:Finset ℕ) at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    simp only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,Function.update_of_ne (show j≠0 by omega),Function.update_of_ne (show j≠30 by omega),Function.update_of_ne (show j≠r by omega),Function.update_of_ne (show j≠14 by omega),Function.update_of_ne (show j≠18 by omega),Function.update_of_ne (show j≠q by omega),Function.update_of_ne (show j≠4 by omega),Function.update_of_ne (show j≠H by omega),Function.update_of_ne (show j≠2 by omega),Function.update_of_ne (show j≠12 by omega)]
theorem solution (hops : NativeWordActionsSpec) : InstalledNewPageSpec := by
  intro R B e w n P ω s
  dsimp only; intro hb pc installed count odd fit
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let a := F (n+1) 2
  let H := F (n+1) (4*B)
  let r := row R B
  let b := bucket R B
  let q := (s.mem b).toNat
  let m := BankWordAction.execute (headOps R B) s.mem
  let out := BankWordAction.execute (paint B) m
  have rest := headEffect R B n s.mem hb count odd fit
  obtain ⟨pages,chosen,disp,header,start,value,stepSize,hframe⟩ := rest
  have big : 32 ≤ a := by dsimp [a,F,base,sharedBankBase,packedPageField]; omega
  have even (j : ℕ) : (a+8*j)%2=0 := by dsimp [a,F,packedPageField]; omega
  have coord (j : ℕ) : a+8*j=F (n+1) (4*j+2) := by dsimp [a,F,packedPageField]; ring
  have range (j : ℕ) (hj : j<B) : a+8*(0+j)<2^w := by
    rw [Nat.zero_add,coord]; apply fieldBound fit (by omega)
    dsimp [stride,sharedBankStride]; omega
  have paintResult := paintExec a big (~~~(0:BitVec w)) B 0 m (by simpa using start) value stepSize range
  simp only [Nat.zero_add] at paintResult
  obtain ⟨lane,keep⟩ := paintResult
  have outs : BankWordAction.execute (allocationOps R B) s.mem=out := by
    change List.foldl _ s.mem (headOps R B++paint B)=_; rw [List.foldl_append]; rfl
  have equal := shape R B e
  have link : PackedCodeAt P e (BankWordAction.code (allocationOps R B)) := equal ▸ installed
  have len : (BankWordAction.code (allocationOps R B)).length=(allocate R B).size := by rw [←equal,(allocate R B).length]
  have result := hops (allocationOps R B) (valid R B) P e w ω s pc link
  rw [len,outs] at result
  obtain ⟨endMem,clock⟩ := result
  rw [endMem]
  have rg : 32 ≤ r ∧ r<a := by
    dsimp [r,row,a,F,base,sharedBankBase,packedPageField]
    have positive : 0<stride*(n+1) := Nat.mul_pos (by dsimp [stride,sharedBankStride]; omega) (by omega)
    omega
  have hbig : 32 ≤ H := by dsimp [H,F,base,sharedBankBase,packedPageField]; omega
  have odd' : q%2=1 := odd
  have notH (j : ℕ) (hj : j<B) : H≠a+8*j := by
    rw [coord]; dsimp [H,F,packedPageField]; omega
  refine ⟨?_,?_,?_,?_,?_,?_,clock⟩
  · exact (keep 30 (by decide) (by intro j hj; omega)).trans pages
  · exact (keep r (by omega) (by intro j hj; omega)).trans chosen
  · have qold : out q=m q := keep q (by omega) (by intro j hj; have := even j; omega)
    exact (congrArg BitVec.toNat qold).trans disp
  · exact (keep H (by omega) notH).trans header
  · intro j hj; change out (F (n+1) (4*j+2))=_; rw [←coord]; exact lane j hj
  · intro x hx untouched
    have x4 : x≠4 := by intro eq; apply hx; simp [eq]
    exact (keep x x4 (fun j hj => by rw [coord]; exact untouched j hj)).trans (hframe x hx)
