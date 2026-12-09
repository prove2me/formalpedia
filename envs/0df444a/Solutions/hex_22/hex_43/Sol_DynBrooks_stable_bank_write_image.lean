-- Prove2me | solution 1 for DynBrooks.stable_bank_write_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:31:17.488525+00:00
-- url     : https://prove2.me/submissions/4edc7f55-b4b7-4556-8eb4-c8399867d464

import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage

open DynBrooks

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem identifies {pages : List ℕ} {row f q b k : ℕ} (nd : pages.Nodup) (pos : 0 < row)
    (fq : f%4 < 2) (look : pages[row-1]?=some q) (odd : q%2=1) (found : directorySlot k∈pages) :
    (f/4,2*(q/2)+f%4)=(b,k) ↔ row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 := by
  have sk := slot_odd k
  have sh := slot_half k
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp look
  have idx : pages.idxOf q=row-1 := by simpa only [← eq] using nd.idxOf_getElem (row-1) valid
  constructor
  · intro h
    have be := congrArg Prod.fst h
    have ke := congrArg Prod.snd h
    change f/4=b at be
    change 2*(q/2)+f%4=k at ke
    have qm : q=directorySlot k := by omega
    rw [qm] at idx
    exact ⟨by omega,by omega⟩
  · rintro ⟨reg,lane⟩
    have r : row-1=pages.idxOf (directorySlot k) := by omega
    rw [r,List.getElem?_idxOf found] at look
    have qm : directorySlot k=q := Option.some.inj look
    apply Prod.ext <;> dsimp only <;> omega

private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem liveOdd {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages) :
    ∀ q∈pages,q%2=1 := by
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  rw [live.2] at mem
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp mem
  exact eq ▸ slot_odd a.2

private theorem image {w B b k : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w) (newCache : ℕ → ℕ) (hb : b<B) (live : LiveDirectoryPages cells pages) (found : directorySlot k∈pages)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B pages (cells.update (b,k) v) (Function.update cache b newCache) j f =
      stableBankField B b k pages (cells.update (b,k) v) v newCache j f (sharedLaneWord B pages cells cache j f) := by
  let i := pages.idxOf (directorySlot k)+1
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let n := pages.length
  have ip : 0 < i := by dsimp [i]; omega
  have inside : i ≤ n := by simpa [i,n] using List.idxOf_lt_length_of_mem found
  have pl : p < 4*B := by dsimp [p]; omega
  have ml : m < 4*B := by dsimp [m]; omega
  have cl : 4*B < c := by dsimp [c,sharedCacheField]; omega
  have pp : p%4<2 := by dsimp [p]; omega
  have mm : m%4=2 := by dsimp [m]; omega
  change _=if j=i ∧ f=p then v else if j=i ∧ f=m then _ else if 0<j ∧ f=c then _ else _
  by_cases out : j=0 ∨ pages.length<j
  · have jp : j≠i := by dsimp [n] at inside; omega
    simp only [sharedLaneWord,if_pos out,jp,false_and,if_false]
    by_cases h : 0<j ∧ f=c
    · have lt : pages.length<j := by omega
      simp only [if_pos h,tournamentCacheWord,if_neg (by omega : ¬ j ≤ pages.length)]
    · rw [if_neg h]
  · have pos : 0<j := by omega
    have le : j ≤ pages.length := by omega
    have idx : j-1<pages.length := by omega
    let bucket := pages[j-1]
    have get : pages[j-1]?=some bucket := List.getElem?_eq_getElem idx
    have odd : bucket%2=1 := liveOdd live _ (List.mem_of_getElem? get)
    have matchRow : j=i ↔ bucket=directorySlot k := by
      have atIdx : pages.idxOf bucket=j-1 := live.1.idxOf_getElem (j-1) idx
      constructor
      · intro same
        have atTarget : j-1=pages.idxOf (directorySlot k) := by dsimp [i] at same; omega
        rw [atTarget,List.getElem?_idxOf found] at get
        exact (Option.some.inj get).symm
      · intro h; rw [h] at atIdx; dsimp [i]; omega
    by_cases data : f<4*B
    · have nc : ¬(0<j ∧ f=c) := by omega
      by_cases payload : f%4<2
      · have nm : ¬(j=i ∧ f=m) := by omega
        simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_pos payload,
          Finsupp.update_apply,if_neg nm,if_neg nc]
        exact if_congr (identifies live.1 pos payload get odd found) rfl rfl
      · have np : ¬(j=i ∧ f=p) := by omega
        by_cases minField : f%4=2
        · simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_neg payload,if_pos minField,if_neg np,if_neg nc]
          by_cases target : j=i ∧ f=m
          · rw [if_pos target]
            have bank : f/4=b := by dsimp [m] at target; omega
            rw [bank,matchRow.mp target.1]
          · rw [if_neg target]
            have err : f/4≠b ∨ bucket≠directorySlot k := by
              by_cases same : bucket=directorySlot k
              · left; intro bank; apply target; exact ⟨matchRow.mpr same,by dsimp [m]; omega⟩
              · exact Or.inr same
            rw [other_cell cells b k (f/4) bucket v odd err]
        · have nm : ¬(j=i ∧ f=m) := by omega
          simp only [sharedLaneWord,if_neg out,if_pos data,if_neg payload,if_neg minField,if_neg np,if_neg nm,if_neg nc]
    · have np : ¬(j=i ∧ f=p) := by omega
      have nm : ¬(j=i ∧ f=m) := by omega
      by_cases header : f=4*B
      · have nc : ¬(0<j ∧ f=c) := by omega
        simp only [sharedLaneWord,if_neg out,if_neg data,if_pos header,if_neg np,if_neg nm,if_neg nc]
      · have good : f<5*B+1 := hf
        simp only [sharedLaneWord,if_neg out,if_neg data,if_neg header,if_pos good,if_neg np,if_neg nm,pos,true_and]
        by_cases isCache : f=c
        · have bank : f-(4*B+1)=b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_pos isCache,bank,Function.update_self,tournamentCacheWord,if_pos le]
        · have bank : f-(4*B+1)≠b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_neg isCache,Function.update_of_ne bank]

theorem solution (hplan : SharedBankWritePlanSpec) : StableBankImageSpec := by
  refine ⟨fun _ _ _ _ cells pages cache v updated => image cells pages cache v updated,?_⟩
  intro R B w cells m st b k v m'
  dsimp only; intro hw hb hk found occupied fit size pages counts dir words
  let after := cells.update (b,k) v
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let newCache := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
  have postPages : afterBankPages B cells st.pages b k v=st.pages := by simp [afterBankPages,found,occupied]
  have postCache : afterBankCache B cells st.pages st.cache b k v=Function.update st.cache b newCache := by
    funext a
    by_cases same : a=b
    · subst a; simp [afterBankCache,found,occupied,after,newCache,i,q]
    · simp [afterBankCache,found,occupied,same]
  have plan := hplan R B w cells m st b k v hb hk hw
  obtain ⟨_,_,_,_,_,_,assemble⟩ := plan
  rw [postPages,postCache] at assemble
  obtain ⟨newSt,_,_⟩ := assemble m' fit size (pages.trans st.pageWord) counts
    (fun p hp => by rw [dir p hp]; exact st.directory p hp) (by
      intro j f hf
      rw [words j f hf,st.arena j f hf]
      exact (image cells st.pages st.cache v newCache hb st.live found j f hf).symm)
  exact ⟨newSt⟩
