-- Prove2me | solution 1 for DynBrooks.retiring_bank_layout
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:23:23.048543+00:00
-- url     : https://prove2.me/submissions/78707d07-da9b-4d72-b590-35833c5f88a3

import Definitions.hex_83.hex_f4.Def_DynBrooks_RetiringBankLayout
open DynBrooks
private theorem cache_eq {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (j f : ℕ) (pos : 0<j) (lo : 4*B<f) (hi : f<sharedBankStride B) :
    sharedLaneWord B pages cells cache j f=tournamentCacheWord w pages.length (cache (f-(4*B+1))) j := by
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,show ¬(j=0 ∨ pages.length<j) by omega,le,
        show ¬ f<4*B by omega,show f≠4*B by omega,show f<5*B+1 from hi]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]
private theorem noncache {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (x y : ℕ → ℕ → ℕ)
    (j f : ℕ) (other : ¬(0<j ∧ 4*B<f)) : sharedLaneWord B pages cells x j f=sharedLaneWord B pages cells y j f := by
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · simp [sharedLaneWord]
  · have fle : f ≤ 4*B := by omega
    rcases lt_or_eq_of_le fle with lt|rfl <;> simp_all [sharedLaneWord]
private theorem clear_last {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (j f : ℕ) (non : 0<pages.length) (hf : f<sharedBankStride B) :
    retiringBankField B pages cells cache j f =
      if j=pages.length ∧ 4*B<f then 0 else sharedLaneWord B pages cells cache j f := by
  unfold retiringBankField
  by_cases cc : 0<j ∧ 4*B<f
  · rw [if_pos cc,cache_eq _ _ _ _ _ cc.1 cc.2 hf]
    unfold tournamentCacheWord;split_ifs <;> first | rfl | omega
  · simp [cc,show ¬(j=pages.length ∧ 4*B<f) by omega]
private theorem relocate_image {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (r moved j f : ℕ) (hr : r<pages.length) (hm : pages[pages.length-1]?=some moved)
    (hf : f<sharedBankStride B) :
    let L := compactPageOrder pages r moved
    sharedLaneWord B L cells cache j f =
      if f≤4*B then
        if j=pages.length then 0 else if j=r+1 then retiringBankField B pages cells cache pages.length f else retiringBankField B pages cells cache j f
      else retiringBankField B pages cells cache j f := by
  let L := compactPageOrder pages r moved
  have hlen : L.length=pages.length-1 := by simp [L,compactPageOrder]
  change sharedLaneWord B L cells cache j f = _
  by_cases low : f≤4*B
  · rw [if_pos low]
    have no (s : ℕ) : ¬(0<s ∧ 4*B<f) := by omega
    simp only [retiringBankField,if_neg (no _)]
    by_cases last : j=pages.length
    · simp [last,sharedLaneWord,show L.length<pages.length by omega]
    by_cases zero : j=0
    · simp [zero,sharedLaneWord,show pages.length≠0 by omega]
    by_cases inside : j ≤ L.length
    · have old : ¬(j=0 ∨ pages.length<j) := by omega
      have new : ¬(j=0 ∨ L.length<j) := by omega
      have lim : j-1<pages.length-1 := by omega
      by_cases target : j=r+1
      · have idx : j-1=r := by omega
        have rf : r<pages.dropLast.length := by simpa [idx] using lim
        have hit : L[j-1]?=some moved := by simp [L,compactPageOrder,idx,List.getElem?_set,rf] <;> omega
        rw [if_neg last,if_pos target]
        simp only [sharedLaneWord,if_neg new,if_neg (show ¬(pages.length=0 ∨ pages.length<pages.length) by omega),hit,hm]
        rcases lt_or_eq_of_le low with yes|yes <;> simp [yes]
      · have dif : r≠j-1 := by omega
        have hit : L[j-1]?=pages[j-1]? := by
          dsimp only [L];rw [compactPageOrder,List.getElem?_set,if_neg dif,List.getElem?_dropLast,if_pos lim]
        simp [last,target,sharedLaneWord,old,new,hit]
    · have jbig : pages.length<j := by omega
      simp [last,show j≠r+1 by omega,sharedLaneWord,jbig,show L.length<j by omega]
  · have high : 4*B<f := by omega
    rw [if_neg low]
    by_cases zero : j=0
    · simp [zero,sharedLaneWord,retiringBankField]
    · simp [retiringBankField,show 0<j by omega,high,cache_eq L cells cache j f (by omega) high hf,hlen]
private theorem refresh_agree (n : ℕ) (x y cache : ℕ → ℕ) (i : ℕ) (le : i≤n)
    (same : ∀ j, 0<j → j≤n → x j=y j) : refreshTournament n x cache i=refreshTournament n y cache i := by
  induction i using Nat.strong_induction_on generalizing cache with
  | h i ih =>
    by_cases z : i=0
    · simp [z,refreshTournament,tournamentPath]
    · have eq : bankNodeMin n x cache i=bankNodeMin n y cache i := by simp [bankNodeMin,same i (by omega) le]
      have unwind (k : ℕ → ℕ) : refreshTournament n k cache i =
          refreshTournament n k (Function.update cache i (bankNodeMin n k cache i)) (i/2) := by
        unfold refreshTournament;rw [tournamentPath,dif_neg z];rfl
      rw [unwind x,unwind y,eq];exact ih _ (by omega) _ (by omega)
private theorem after_key {w} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (r moved b : ℕ)
    (hr : r<pages.length) (hm : pages[pages.length-1]?=some moved)
    (j : ℕ) (hj : 0<j) (hi : j≤pages.length-1) :
    erasedKeys pages.length (sharedRowKeys cells pages b) (r+1) j=sharedRowKeys cells (compactPageOrder pages r moved) b j := by
  have lim : j-1<pages.length-1 := by omega
  have non : pages.length≠0 := by omega
  by_cases target : j=r+1
  · subst j
    have rf : r<pages.length-1 := by omega
    have lt : r+1<pages.length := by omega
    simp [erasedKeys,lt,compactPageOrder,sharedRowKeys,rf,non,hm]
  · have diff : r≠j-1 := by omega
    have id : (compactPageOrder pages r moved)[j-1]?=pages[j-1]? := by
      rw [compactPageOrder,List.getElem?_set,if_neg diff,List.getElem?_dropLast,if_pos lim]
    unfold erasedKeys
    split <;> simp [Function.update_of_ne target,sharedRowKeys,id]
theorem solution : RetiringBankLayoutSpec := by
  constructor
  · intro w B b k cells pages cache v mem empty
    let r := pages.idxOf (directorySlot k)
    have hr : r<pages.length := List.idxOf_lt_length_of_mem mem
    have len : pages.length-1<pages.length := by omega
    let moved := pages[pages.length-1]
    have hm : pages[pages.length-1]?=some moved := List.getElem?_eq_getElem len
    simp only [afterBankPages,mem,if_true,empty,Bool.false_eq_true,if_false,hm,Option.getD_some]
    refine ⟨by simp [compactPageOrder],?_,?_,?_,?_⟩
    · intro j f hf;exact clear_last _ _ _ _ _ (by omega) hf
    · intro j f hf
      unfold retiringBankField
      split <;> rename_i h
      · rfl
      · exact noncache _ _ _ _ _ _ h
    · intro j f hf;exact relocate_image _ _ _ r moved j f hr hm hf
    · intro a
      simp only [afterBankCache,mem,if_true,empty,Bool.false_eq_true,if_false,erasedCache]
      by_cases le : r+1<pages.length
      · change (if r+1<pages.length then _ else _) = (if r+1<pages.length then _ else _)
        rw [if_pos le,if_pos le]
        exact refresh_agree _ _ _ _ _ (by omega) (after_key _ _ _ _ a hr hm)
      · change (if r+1<pages.length then _ else _) = (if r+1<pages.length then _ else _)
        rw [if_neg le,if_neg le];rfl
  · intro w B pages cells cache j f hf pos le
    unfold retiringBankField
    by_cases high : 4*B<f
    · rw [if_pos ⟨pos,high⟩,cache_eq _ _ _ _ _ pos high hf]
      simp [tournamentCacheWord,le,show j≤pages.length by omega]
    · simp [high]
