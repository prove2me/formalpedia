-- Prove2me | solution 1 for DynBrooks.verify_existing_page_bank_insert
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:41.551753+00:00
-- url     : https://prove2.me/submissions/c55651aa-2b7e-4451-bf19-bd0301b1f883

import Definitions.hex_b7.hex_94.Def_DynBrooks_SuccessfulInsertCase

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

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

private theorem chunkSize (R B : ℕ) (g : Bool) (b done : ℕ) :
    (chunk R B g b done).size=(chunk R B g b 0).size := rfl

private theorem codeBound (R B : ℕ) (g : Bool) (b e done : ℕ) (hb : b<B) :
    (code R B g b e done).length ≤ span R B := by
  have upper : max (chunk R B true b 0).size (chunk R B false b 0).size ≤ span R B :=
    Finset.le_sup (f:=fun a => max (chunk R B true a 0).size (chunk R B false a 0).size) (Finset.mem_range.mpr hb)
  rw [code,(chunk R B g b done).length,chunkSize]
  cases g
  · exact (le_max_right _ _).trans upper
  · exact (le_max_left _ _).trans upper

private theorem path_bound (h i : ℕ) (hi : i < 2^h) : (tournamentPath i).length ≤ h := by
  induction h generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [tournamentPath]
  | succ h ih =>
    by_cases hz : i = 0
    · simp [hz,tournamentPath]
    · have hq : i/2 < 2^h := by rw [pow_succ] at hi; omega
      rw [tournamentPath, dif_neg hz,List.length_cons]
      exact Nat.succ_le_succ (ih _ hq)

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0<j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

private theorem closeImage {R B b w} (hw : 0<w) (hb : b<B) (himage : StableBankImageSpec)
    (s pre : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (prepared : InsertPrepared R B b s pre cells st) (mid final : ℕ → BitVec w) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let i := st.pages.idxOf q+1
    let v := s.mem 10
    let after := cells.update (b,k) v
    let updated := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let p := 4*b+k%2
    let m := 4*b+2
    let c := sharedCacheField B b
    q∈st.pages → bankPageOccupied B after q=true → bankFits (sharedBankGuard R B) w after.support.card →
    (∀j,0<j → ∀g,g<sharedBankStride B → mid (F j g)=stableBankField B b k st.pages after v updated j g (s.mem (F j g))) →
    (∀a,a∉installedRepairTemps → a≠F i p → a≠F i m → (∀j∈tournamentPath i,a≠F j c) → mid a=pre.mem a) →
    final (row R B)=0 → final (bucket R B)=0 → final (last R B)=0 → final (parent R B)=0 →
    (∀a,a≠row R B → a≠bucket R B → a≠last R B → a≠parent R B → final a=mid a) →
    Nonempty (SharedBankStorage R B w after final) ∧ ∀a<R,final (packedCoreReg a)=s.mem (packedCoreReg a) := by
  dsimp only; intro found occupied cap fields midFrame zR zQ zL zP finFrame
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let after := cells.update (b,k) v
  let updated := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let r := row R B
  let t := bucket R B
  let l := last R B
  let h := parent R B
  obtain ⟨_,_,_,_,size,pages,counts,_,dir,_,prepFrame⟩ := prepared
  have hd (j g : ℕ) : 2*base ≤ F j g := by dsimp [F,packedPageField]; omega
  have ge : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have rge : 2*base ≤ r := hd 0 2
  have tge : 2*base ≤ t := hd 0 3
  have lge : 2*base ≤ l := hd 0 (4*B)
  have hge : 2*base ≤ h := hd 0 (4*B+1)
  have source (a : ℕ) (lo : 28 ≤ a) (up : a<2*base) : final a=pre.mem a := by
    have nd (j g : ℕ) : a≠F j g := by have := hd j g; omega
    have scratch : a∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    exact (finFrame a (by change a≠r; omega) (by change a≠t; omega) (by change a≠l; omega) (by change a≠h; omega)).trans
      (midFrame a scratch (nd i p) (nd i m) (fun j _ => nd j c))
  have even (j g : ℕ) : F j g%2=0 := by simp [F,packedPageField]
  have od (a : ℕ) (odd : a%2=1) : final a=s.mem a := by
    have nd (j g : ℕ) : a≠F j g := by have := even j g; omega
    have scratch : a∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    exact (finFrame a (nd 0 2) (nd 0 3) (nd 0 (4*B)) (nd 0 (4*B+1))).trans
      ((midFrame a scratch (nd i p) (nd i m) (fun j _ => nd j c)).trans (dir a odd))
  have cs (a : ℕ) (ha : a<B) : 32 ≤ packedCountReg R a ∧ packedCountReg R a<2*base := by
    dsimp [base,sharedBankBase,packedCountReg,packedCoreReg]; omega
  have rt : 2<stride ∧ 3<stride ∧ 4*B<stride ∧ 4*B+1<stride := by dsimp [stride,sharedBankStride]; omega
  have Psmall : p<stride := by dsimp [p,stride,sharedBankStride]; omega
  have Msmall : m<stride := by dsimp [m,stride,sharedBankStride]; omega
  have Csmall : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have ip : 0 < i := by dsimp [i]; omega
  have raw (j g : ℕ) (hg : g<stride) : final (F j g)=stableBankField B b k st.pages after v updated j g (s.mem (F j g)) := by
    by_cases zero : j=0
    · subst j
      have orig : s.mem (F 0 g)=0 := by rw [st.arena _ _ hg]; simp [sharedLaneWord]
      have rhs : stableBankField B b k st.pages after v updated 0 g (s.mem (F 0 g))=0 := by
        simp [stableBankField,orig]
      rw [rhs]
      by_cases fr : g=2
      · subst g; exact zR
      by_cases ft : g=3
      · subst g; exact zQ
      by_cases fl : g=4*B
      · subst g; exact zL
      by_cases fh : g=4*B+1
      · subst g; exact zP
      have diff (a : ℕ) (ha : a<stride) (other : g≠a) : F 0 g≠F 0 a := fun e => other ((sameField hg ha).mp e).2
      have low := hd 0 g
      have scratch : F 0 g∉installedRepairTemps := by simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
      have later (a j : ℕ) (ha : a<stride) (jpos : 0<j) : F 0 g≠F j a := by
        intro eq; have z := ((sameField hg ha).mp eq).1; omega
      have untouched : pre.mem (F 0 g)=s.mem (F 0 g) := by
        apply prepFrame; change F 0 g∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
        have ar : F 0 g≠r := diff 2 rt.1 fr
        have at' : F 0 g≠t := diff 3 rt.2.1 ft
        have countBound := cs b hb
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      exact (finFrame (F 0 g) (diff _ rt.1 fr) (diff _ rt.2.1 ft) (diff _ rt.2.2.1 fl) (diff _ rt.2.2.2 fh)).trans
        ((midFrame _ scratch (later p i Psmall ip) (later m i Msmall ip)
          (fun j mem => later c j Csmall (pathPositive i j mem))).trans (untouched.trans orig))
    · have off (a : ℕ) (ha : a<stride) : F j g≠F 0 a := fun eq => zero ((sameField hg ha).mp eq).1
      exact (finFrame _ (off _ rt.1) (off _ rt.2.1) (off _ rt.2.2.1) (off _ rt.2.2.2)).trans (fields j (by omega) g hg)
  refine ⟨himage.2 R B w cells s.mem st b k v final hw hb (s.mem 6).isLt found occupied cap
    ((source 28 (by decide) (by omega)).trans size) ((source 30 (by decide) (by omega)).trans pages)
    (fun a ha => (source _ (by have := (cs a ha).1; omega) (cs a ha).2).trans (counts a ha)) od raw,?_⟩
  intro a ha
  have bounds : 32 ≤ packedCoreReg a ∧ packedCoreReg a < packedCountReg R b := by dsimp [packedCoreReg,packedCountReg]; omega
  have bc := cs b hb
  apply (source _ (by omega) (by omega)).trans; apply prepFrame
  change packedCoreReg a∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
  simp only [Finset.mem_insert,Finset.mem_singleton]; omega
private theorem codeLength (R B b e done : ℕ) :
    (code R B true b e done).length=(PhysicalBankChanges.guard R B).size+(identify R B).size+
      (counterUpdate R b true).size+4+(existingArm R B b).size+1+(newArm R B b).size+5 := by
  rw [code,(chunk R B true b done).length]
  change ((PhysicalBankChanges.guard R B).size+((identify R B).size+((counterUpdate R b true).size+
    ((3+(2+(existingArm R B b).size+(newArm R B b).size))+0))))+5=_
  omega

private theorem ticks {R B b e done : ℕ} (hb : b<B) (t0 t1 i M : ℕ) (hi : i ≤ M)
    (time0 : t0 ≤ (PhysicalBankChanges.guard R B).size+(identify R B).size+(counterUpdate R b true).size+4)
    (time1 : t1 ≤ (existingArm R B b).size+29*(tournamentPath i).length+2) :
    ((t0+t1+1+5:ℕ):ℝ) ≤ timeFactor R B*((Nat.clog 2 (M+2):ℝ)+1) := by
  let L := Nat.clog 2 (M+2)
  have room := Nat.le_pow_clog (b:=2) (by decide) (M+2)
  have path : (tournamentPath i).length ≤ L := path_bound L i (by dsimp [L]; omega)
  have prog := codeBound R B true b e done hb
  rw [codeLength] at prog
  let H := 10*(B+1)*(span R B+1)
  have a : 10*(span R B+1) ≤ H := Nat.mul_le_mul_right _ (show 10 ≤ 10*(B+1) by omega)
  have hl : 29 ≤ H := by omega
  have hs : span R B+2 ≤ H := by omega
  have bump := Nat.mul_le_mul_right L hl
  have cost : t0+t1+1+5 ≤ H*(L+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  change ((t0+t1+1+5:ℕ):ℝ) ≤ (H:ℝ)*((L:ℝ)+1)
  exact_mod_cast cost

theorem solution (hentry : InstalledInsertEntrySpec) (harm : StableBankArmSpec) (hmeta : InstalledBankMetadataSpec)
    (himage : StableBankImageSpec) (hplan : SharedBankWritePlanSpec) (R B : ℕ) : SuccessfulInsertCase R B true := by
  intro b hb P e done w ω s cells st
  dsimp only; intro hw pc codeAt old value cap chosen
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let after := cells.update (b,k) v
  let E := existingEntry R B b e
  let J := insertJoin R B b e
  let X := existingArm R B b
  let S := (code R B true b e done).length
  have found : q∈st.pages := of_decide_eq_true chosen
  have occupied : bankPageOccupied B after q=true := by
    have plan := hplan R B w cells s.mem st b k v hb (s.mem 6).isLt (by omega)
    apply plan.2.2.1.mpr
    have nz : (cells.update (b,k) v) (b,k)≠0 := by simpa only [Finsupp.update_apply,if_pos rfl,if_true] using value
    exact Finset.mem_image.mpr ⟨(b,k),Finsupp.mem_support_iff.mpr nz,rfl⟩
  have first := hentry R B b e done w P ω s cells st hw hb pc codeAt old value cap
  obtain ⟨armAt,skip,_,finishAt,t0,time0,zeroPC,prepared,early⟩ := first
  let pre := run P ω s t0
  have prepPC : pre.pc=E := by change pre.pc=(if q∈st.pages then E else newEntry R B b e) at zeroPC; rwa [if_pos found] at zeroPC
  have key : pre.mem 6=s.mem 6 := prepared.1
  have val : pre.mem 10=s.mem 10 := prepared.2.1
  have arg : pre.mem (row R B)=BitVec.ofNat w i := by
    have idx : pageNumber st.pages q=i := by simp [pageNumber,found,i]
    exact prepared.2.2.1.trans (congrArg (BitVec.ofNat w) idx)
  have view := prepared.2.2.2.2.2.2.2.1
  have dirs := prepared.2.2.2.2.2.2.2.2.1
  have arena := prepared.2.2.2.2.2.2.2.2.2.1
  have arm := harm R B b E w P ω pre cells s.mem st
  dsimp only at arm; rw [key,val] at arm
  obtain ⟨t1,time1,armPC,fields,frame,during⟩ := arm hw hb prepPC armAt found occupied arg view dirs arena
  let post := run P ω pre t1
  let jumped : Config w := {post with pc:=J}
  have jmp : step P ω post=jumped := by
    have label : post.pc=E+X.size := armPC
    change P[E+X.size]?=some (.jmp J) at skip
    simp only [step,label,skip,jumped]
  have closing := hmeta.2.2 R B J done w P ω jumped rfl finishAt
  obtain ⟨donePC,rowZero,bucketZero,lastZero,parentZero,clearFrame,late⟩ := closing
  let final := run P ω jumped 5
  have finalRun : run P ω s (t0+t1+1+5)=final := by
    rw [forward,forward,forward]; change run P ω (step P ω post) 5=final; rw [jmp]
  have image := closeImage (by omega) hb himage s pre cells st prepared post.mem final.mem
    found occupied cap fields frame rowZero bucketZero lastZero parentZero clearFrame
  have digits : e+S=J+5 := by
    dsimp [S,J]; rw [codeLength]; unfold insertJoin newEntry existingEntry; omega
  have body : E+X.size+1 ≤ J := by dsimp [E,X,J,insertJoin,newEntry]; omega
  have e0 : e ≤ E := by dsimp [E,existingEntry]; omega
  refine ⟨t0+t1+1+5,by omega,?_,?_,?_,?_,?_⟩
  · rw [finalRun]; exact donePC
  · rw [finalRun]; exact image.1
  · rw [finalRun]; exact image.2
  · intro j hj
    change e ≤ (run P ω s j).pc ∧ (run P ω s j).pc<e+S
    by_cases h0 : j<t0
    · obtain ⟨lo,up⟩ := early j h0; change (run P ω s j).pc<E at up; exact ⟨lo,by omega⟩
    · let j1 := j-t0
      have eq1 : j=t0+j1 := by dsimp [j1]; omega
      rw [eq1,forward]; change e ≤ (run P ω pre j1).pc ∧ (run P ω pre j1).pc<e+S
      by_cases h1 : j1<t1
      · obtain ⟨lo,up⟩ := during j1 h1; change (run P ω pre j1).pc<E+X.size at up; exact ⟨e0.trans lo,by omega⟩
      · let j2 := j1-t1
        have eq2 : j1=t1+j2 := by dsimp [j2]; omega
        rw [eq2,forward]; change e ≤ (run P ω post j2).pc ∧ (run P ω post j2).pc<e+S
        by_cases jump : j2=0
        · rw [jump]; change e ≤ post.pc ∧ post.pc<e+S; have reached : post.pc=E+X.size := armPC; omega
        · let j3 := j2-1
          have eq3 : j2=1+j3 := by dsimp [j3]; omega
          have l3 : j3<5 := by omega
          rw [eq3,forward]; change e ≤ (run P ω (step P ω post) j3).pc ∧ (run P ω (step P ω post) j3).pc<e+S
          rw [jmp,late j3 l3]; omega
  · have il : i ≤ st.pages.length := by dsimp [i]; exact List.idxOf_lt_length_of_mem found
    have ns := nbound st.live
    have lim : i ≤ max cells.support.card after.support.card := il.trans (ns.trans (le_max_left _ _))
    exact ticks (e:=e) (done:=done) hb t0 t1 i _ lim time0 time1
