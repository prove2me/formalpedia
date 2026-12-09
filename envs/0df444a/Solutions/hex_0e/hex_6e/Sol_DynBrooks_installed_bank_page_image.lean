-- Prove2me | solution 1 for DynBrooks.installed_bank_page_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:25:14.379857+00:00
-- url     : https://prove2.me/submissions/5204ae91-b920-47c5-ada1-6d3034b40733

import Definitions.hex_9c.hex_a9.Def_DynBrooks_InstalledBankPageImage

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem pbound (pages : List ℕ) (k : ℕ) : pageNumber pages k ≤ pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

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

private theorem append_page (pages : List ℕ) (bucket key : ℕ) (fresh : bucket ∉ pages) :
    pageNumber (pages++[bucket]) key = if key=bucket then pages.length+1 else pageNumber pages key := by
  by_cases hk : key=bucket
  · subst key
    simp [pageNumber,List.idxOf_append_of_notMem fresh]
  · by_cases hm : key ∈ pages
    · simp [pageNumber,hk,hm,List.idxOf_append_of_mem hm]
    · simp [pageNumber,hk,hm]

private theorem view {w R B} (d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (cache : ℕ → ℕ → ℕ)
    (cap : bankFits (sharedBankGuard R B) w L.length)
    (support : ∀ b k,cells (b,k)≠0 → directorySlot k∈L)
    (dir : ∀a,a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a)
    (raw : ∀j,0<j → ∀f,f<sharedBankStride B → d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j f)=
      sharedLaneWord B L cells cache j f)
    (sent : ∀ b<B,∀p,p<2 → d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+p))=0) :
    BankPayloadView (sharedBankBase R B) B d cells := by
  intro b hb k _
  let f := 4*b+k%2
  let i := pageNumber L (directorySlot k)
  have hp : k%2 < 2 := Nat.mod_lt _ (by decide)
  have lanes : f < 4*B := by dsimp [f]; omega
  have fl : f < sharedBankStride B := by unfold sharedBankStride; omega
  have addr : payloadAddress d.mem (sharedBankBase R B) b k=
      packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
    rw [payloadAddress,dir _ (slot_odd k),packedPageField,payloadLane]
    dsimp [i,f]; ring
  have il : i ≤ L.length := pbound _ _
  change payloadAddress d.mem (sharedBankBase R B) b k < 2^w ∧ d.mem (payloadAddress d.mem (sharedBankBase R B) b k)=_
  rw [addr]
  refine ⟨fieldBound cap (by omega) fl,?_⟩
  by_cases present : directorySlot k∈L
  · have eq : i=L.idxOf (directorySlot k)+1 := by simp [i,pageNumber,present]
    have nz : i≠0 := by omega
    have rb : f/4=b := by dsimp [f]; omega
    have rp : f%4=k%2 := by dsimp [f]; omega
    rw [raw i (by omega) f fl,sharedLaneWord,if_neg (by omega : ¬(i=0 ∨ L.length < i))]
    simp only [if_pos lanes,
      rb,rp,if_pos hp,eq,Nat.add_one_sub_one,List.getElem?_idxOf present,Option.getD_some,slot_half,Nat.div_add_mod]
  · have z : cells (b,k)=0 := by by_contra v; exact present (support b k v)
    have iz : i=0 := by simp [i,pageNumber,present]
    rw [iz,z]; exact sent b hb _ hp
theorem solution (hnew : InstalledNewPageSpec) (hlayout : FreshBankLayoutSpec) : InstalledBankPageImageSpec := by
  intro R B b e w P ω s pre cells st
  dsimp only
  intro hb fresh cap prep pc code
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let n := st.pages.length
  let L := st.pages++[q]
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let r := row R B
  let A := allocate R B
  let d := run P ω pre A.size
  obtain ⟨key,value,_,bucketWord,_,oldCount,_,_,odds,positives,oldFrame⟩ := prep
  have odd : q%2=1 := slot_odd _
  have Bpos : 0<B := by omega
  have hwq : (pre.mem (bucket R B)).toNat=q := bucketWord
  have u := hnew R B e w n P ω pre Bpos pc code (oldCount.trans st.pageWord) (hwq ▸ odd) cap
  change _ ∧ _ ∧ (d.mem (pre.mem (bucket R B)).toNat).toNat=_ ∧ _ at u
  rw [hwq] at u
  obtain ⟨count,rowWord,position,header,mins,frame,clock⟩ := u
  change ∀a,a∉({0,2,4,12,14,18,30,r,q,F (n+1) (4*B)}:Finset ℕ) →
    (∀b<B,a≠F (n+1) (4*b+2)) → d.mem a=pre.mem a at frame
  have low (j f : ℕ) : 32 ≤ F j f := by dsimp [F,base,sharedBankBase,packedPageField]; omega
  have allEven (j f : ℕ) : F j f%2=0 := by simp [F,packedPageField]
  have rsmall : 2<stride ∧ 4*B<stride := by dsimp [stride,sharedBankStride]; omega
  have msmall (a : ℕ) (h : a<B) : 4*a+2<stride := by dsimp [stride,sharedBankStride]; omega
  have rlo : 32 ≤ r := low 0 2
  have re : r%2=0 := allEven 0 2
  have src (a : ℕ) (h : a=6 ∨ a=10) : d.mem a=pre.mem a := by
    apply frame
    · have := low (n+1) (4*B); simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    · intro t _; have := low (n+1) (4*t+2); omega
  have dir (a : ℕ) (h : a%2=1) : (d.mem a).toNat=2*stride*pageNumber L a := by
    rw [show pageNumber L a=(if a=q then n+1 else pageNumber st.pages a) from append_page _ _ _ fresh]
    by_cases same : a=q
    · rw [if_pos same,same]; exact position
    rw [if_neg same]
    have fr : d.mem a=pre.mem a := by
      apply frame
      · have := allEven (n+1) (4*B); simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      · intro t _; have := allEven (n+1) (4*t+2); omega
    rw [fr,odds a h,st.directory a h]
  have preg (j f : ℕ) (hj : 0<j) (hf : f<stride) : pre.mem (F j f)=sharedLaneWord B st.pages cells st.cache j f :=
    (positives j hj f hf).trans (st.arena j f hf)
  have image := (hlayout.1 w B b k cells st.pages st.cache (s.mem 10) hb st.live fresh).1
  have raw (j : ℕ) (hj : 0<j) (f : ℕ) (hf : f<stride) : d.mem (F j f)=sharedLaneWord B L cells (freshLeafCache w n st.cache) j f := by
    rw [image j f hf]
    unfold allocatedBankField
    by_cases hdr : j=n+1 ∧ f=4*B
    · rw [if_pos hdr,hdr.1,hdr.2,header]
      change pre.mem (bucket R B)=BitVec.ofNat w q
      rw [←hwq]; simp
    rw [if_neg hdr]; by_cases m : j=n+1 ∧ f<4*B ∧ f%4=2
    · rw [if_pos m,m.1]
      have eq : f=4*(f/4)+2 := by omega
      conv_lhs => arg 2; arg 2; rw [eq]
      exact mins (f/4) (by omega)
    rw [if_neg m,←preg j f hj hf]
    apply frame
    · have ge := low j f; have ev := allEven j f
      have off : F j f≠r := fun eq => by have := ((sameField hf rsmall.1).mp eq).1; omega
      have noH : F j f≠F (n+1) (4*B) := fun eq => hdr ((sameField hf rsmall.2).mp eq)
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    · intro t ht eq; obtain ⟨x,y⟩ := (sameField hf (msmall t ht)).mp eq; exact m ⟨x,by omega,by omega⟩
  have support (a t : ℕ) (val : cells (a,t)≠0) : directorySlot t∈L := by
    apply List.mem_append_left
    apply List.mem_toFinset.mp
    rw [st.live.2]
    exact Finset.mem_image.mpr ⟨(a,t),Finsupp.mem_support_iff.mpr val,rfl⟩
  have sent (a : ℕ) (ab : a<B) (p : ℕ) (hp : p<2) : d.mem (F 0 (4*a+p))=0 := by
    let f := 4*a+p
    have hf : f<stride := by dsimp [f,stride,sharedBankStride]; omega
    have nf : f≠2 ∧ f≠3 := by dsimp [f]; omega
    have nr : F 0 f≠r := fun eq => nf.1 ((sameField hf rsmall.1).mp eq).2
    have off (g : ℕ) (hg : g<stride) : F 0 f≠F (n+1) g := fun eq => by have := ((sameField hf hg).mp eq).1; omega
    have low0 := low 0 f; have ev := allEven 0 f
    have df : d.mem (F 0 f)=pre.mem (F 0 f) := by
      apply frame
      · have ng := off (4*B) rsmall.2; simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      · intro t ht; exact off _ (msmall _ ht)
    have pf : pre.mem (F 0 f)=s.mem (F 0 f) := by
      apply oldFrame
      have sp : 3<stride := by dsimp [stride,sharedBankStride]; omega
      have nt : F 0 f≠bucket R B := fun eq => nf.2 ((sameField hf sp).mp eq).2
      have cr : packedCountReg R b<F 0 f := by dsimp [packedCountReg,packedCoreReg,F,packedPageField,base,sharedBankBase]; omega
      change F 0 f∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,bucket R B}:Finset ℕ)
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    change d.mem (F 0 f)=0
    rw [df,pf,st.arena 0 f hf]; simp [sharedLaneWord]
  have cL : bankFits (sharedBankGuard R B) w L.length := by simpa [L,n] using cap
  exact ⟨(src _ (Or.inl rfl)).trans key,(src _ (Or.inr rfl)).trans value,rowWord,count,dir,raw,
    view d cells L (freshLeafCache w n st.cache) cL support dir raw sent,frame,clock⟩
