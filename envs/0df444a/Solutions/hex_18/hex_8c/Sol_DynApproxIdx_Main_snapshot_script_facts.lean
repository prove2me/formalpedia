-- Prove2me | solution 1 for DynApproxIdx.Main.snapshot_script_facts
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:51:09.213778+00:00
-- url     : https://prove2.me/submissions/a70821e6-29e8-445b-988e-498d6f6d2a8d

import Definitions.hex_37.hex_e1.Def_DynApproxIdx_Main_SnapshotScript

open DynApproxIdx.Main

private abbrev runText (T : List ℕ) (os : List Op) := os.foldl (fun t o => o.apply t) T

private theorem valid_append (T : List ℕ) (a b : List Op) :
    ValidFrom T (a ++ b) ↔ ValidFrom T a ∧ ValidFrom (runText T a) b := by
  induction a generalizing T with
  | nil => simp [ValidFrom]
  | cons o a ih => simp [ValidFrom, ih, and_assoc, runText]

private theorem at_next (σ : List Op) {i : ℕ} (hi : i < σ.length) :
    textAt σ (i+1) = σ[i].apply (textAt σ i) := by
  rw [textAt, List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

private theorem valid_next {σ : List Op} (hv : ValidSeq σ) {i : ℕ} (hi : i < σ.length) :
    σ[i].Valid (textAt σ i) := by
  have H := (valid_append [] (σ.take i) (σ.drop i)).mp (by simpa [ValidSeq] using hv)
  have he : σ.drop i = σ[i] :: σ.drop (i+1) := List.drop_eq_getElem_cons hi
  rw [he] at H
  exact H.2.1

private theorem max_test (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem size_bound (k : ℕ) (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    prefixSize k σ i ≤ maxLen k σ := by
  have h := (max_test _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)
  exact max_le (h.2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)) h.1

private theorem original_word {σ : List Op} {o : Op} (ho : o ∈ σ) {x : ℕ} (hx : x ∈ o.words) :
    x ≤ maxWord σ :=
  ((max_test _ _ _).mp (show maxWord σ ≤ maxWord σ from le_rfl)).2 _ (List.mem_flatMap.mpr ⟨o, ho, hx⟩)

private theorem alphabet_bound (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    ∀ x ∈ textAt σ i, x ≤ maxWord σ := by
  induction i with
  | zero => simp [textAt]
  | succ i ih =>
    have hlt : i < σ.length := by omega
    rw [at_next σ hlt]
    have H := ih (by omega)
    have hmem : σ[i] ∈ σ := List.getElem_mem hlt
    generalize he : σ[i] = o at hmem ⊢
    intro x hx
    cases o with
    | ins a y =>
      rcases List.mem_append.mp hx with hx | hx
      · exact H _ (List.mem_of_mem_take hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact original_word hmem (by simp [Op.words])
        · exact H _ (List.mem_of_mem_drop hx)
    | del a => exact H _ (List.mem_of_mem_eraseIdx hx)
    | qry κ pat => exact H _ hx

private theorem load_length (i : ℕ) (xs : List ℕ) : (appendLetters i xs).length = xs.length := by
  induction xs generalizing i <;> simp [appendLetters, *]

private theorem load_valid (T xs : List ℕ) : ValidFrom T (appendLetters T.length xs) := by
  induction xs generalizing T with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · exact le_rfl
    · simpa [Op.apply] using ih (T ++ [x])

private theorem load_prefix (T xs : List ℕ) (i : ℕ) :
    runText T ((appendLetters T.length xs).take i) = T ++ xs.take i := by
  induction xs generalizing T i with
  | nil => simp [appendLetters, runText]
  | cons x xs ih =>
    cases i with
    | zero => simp [runText]
    | succ i =>
      simpa [appendLetters, runText, Op.apply] using ih (T ++ [x]) i

private theorem load_mem {pos : ℕ} {xs : List ℕ} {o : Op} (h : o ∈ appendLetters pos xs) :
    ∃ i x, o = .ins i x ∧ i < pos + xs.length ∧ x ∈ xs := by
  induction xs generalizing pos with
  | nil => simp [appendLetters] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,_,rfl,by simp,by simp⟩
    · obtain ⟨a,x,rfl,ha,hx⟩ := ih h
      exact ⟨a,x,rfl,by simp; omega,by simp [hx]⟩

private theorem del_pad (T : List ℕ) (m : ℕ) :
    (Op.del T.length).apply (T ++ List.replicate (m+1) 0) = T ++ List.replicate m 0 := by
  simp [Op.apply, List.eraseIdx_append, List.replicate_succ]

private theorem unpad_valid (T : List ℕ) (m : ℕ) :
    ValidFrom (T ++ List.replicate m 0) (List.replicate m (.del T.length)) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [List.replicate_succ (n := m) (a := Op.del T.length)]
    exact ⟨by simp [Op.Valid], by rw [del_pad]; exact ih⟩

private theorem unpad_run (T : List ℕ) (m a : ℕ) (ha : a ≤ m) :
    runText (T ++ List.replicate m 0) (List.replicate a (.del T.length)) = T ++ List.replicate (m-a) 0 := by
  induction a generalizing m with
  | zero => simp [runText]
  | succ a ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [List.replicate_succ (n := a), runText, List.foldl_cons, del_pad]
    simpa only [Nat.succ_sub_succ_eq_sub] using ih m (by omega)

private theorem snapshot_facts (k : ℕ) (σ : List Op) (u : ℕ) (hu : u ≤ σ.length) :
    ScriptFacts k σ u 0 (snapshotScript k (textAt σ u)) := by
  let T := textAt σ u
  let s := prefixSize k σ u
  let m := s - T.length
  let U := T ++ List.replicate m 0
  let a := appendLetters 0 U
  let b := List.replicate m (Op.del T.length)
  have hs : s = max T.length (2^k) := rfl
  have hN := size_bound k σ u hu
  have hU : U.length = s := by simp [U,m]; omega
  have ha : a.length = s := (load_length 0 U).trans hU
  have hb : b.length = m := List.length_replicate ..
  have hfull : runText [] a = U := by
    have := load_prefix [] U a.length
    rw [show (appendLetters [].length U).take a.length = a by exact List.take_length] at this
    rwa [List.take_of_length_le (show U.length ≤ a.length by omega)] at this
  have hinit (i : ℕ) (hi : i ≤ s) : textAt (a++b) i = U.take i := by
    rw [textAt,List.take_append_of_le_length (ha ▸ hi)]
    simpa [a] using load_prefix [] U i
  have htail (i : ℕ) (hi : s ≤ i) :
      textAt (a++b) i = T ++ List.replicate (m - min (i-s) m) 0 := by
    rw [textAt,List.take_append,List.take_of_length_le (ha ▸ hi),List.foldl_append]
    change runText (runText [] a) (b.take (i-a.length)) = _
    rw [hfull,ha]
    simpa [b,List.take_replicate,U] using unpad_run T m (min (i-s) m) (min_le_right ..)
  change ScriptFacts k σ u 0 (a++b)
  constructor
  · apply (valid_append [] a b).mpr
    exact ⟨load_valid [] U, by rw [hfull]; exact unpad_valid T m⟩
  · change s ≤ (a++b).length
    simp [ha]
  · change (a++b).length ≤ 2*s+0
    rw [List.length_append,ha,hb]; dsimp [m]; omega
  · intro i hi
    have hlt : i < a.length := by simpa [ha] using hi
    rw [List.getElem?_append_left hlt]
    obtain ⟨pos,x,ho,_,_⟩ := load_mem (show a[i] ∈ appendLetters 0 U from List.getElem_mem hlt)
    exact ⟨pos,x,List.getElem?_eq_some_iff.mpr ⟨hlt,ho⟩⟩
  · rw [List.length_append,ha,hb,htail _ (by omega)]
    simp [T]
  · intro i hi _
    left
    change max (textAt (a++b) i).length (2^k) = s
    rw [htail i hi]
    simp only [List.length_append,List.length_replicate]
    dsimp [m]; omega
  · intro i _
    by_cases h : i ≤ s
    · rw [hinit i h, List.length_take, hU]
      exact (min_le_right _ _).trans hN
    · rw [htail i (by omega),List.length_append,List.length_replicate]
      dsimp [m]; omega
  · intro o ho x hx
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨p,y,rfl,hp,hy⟩ := load_mem (show o ∈ appendLetters 0 U from ho)
      simp [Op.words] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.zero_le _
      · simp only [Nat.zero_add,hU] at hp
        exact hp.le.trans (hN.trans (le_max_left _ _))
      · rcases List.mem_append.mp hy with ht | hpad
        · exact (alphabet_bound σ u hu _ ht).trans (le_max_right _ _)
        · have hy0 := (List.mem_replicate.mp hpad).2
          simp [hy0]
    · have he := (List.mem_replicate.mp (show o ∈ List.replicate m (.del T.length) from ho)).2
      subst o
      simp only [Op.words,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · have : 1 ≤ s := (Nat.one_le_two_pow).trans (le_max_right T.length _)
        exact this.trans (hN.trans (le_max_left _ _))
      · exact (show T.length ≤ s from le_max_left _ _).trans (hN.trans (le_max_left _ _))

theorem solution (k : ℕ) (σ : List Op) (hv : ValidSeq σ) (u v r : ℕ)
    (hr : u+r ≤ σ.length) : ScriptFacts k σ u r (copyScript k σ u v r) := by
  induction r with
  | zero => exact snapshot_facts k σ u (by omega)
  | succ r ih =>
    have hlt : u+r < σ.length := by omega
    specialize ih (by omega)
    let o := σ[u+r]
    let τ := copyScript k σ u v r
    have hget : σ[u+r]? = some o := List.getElem?_eq_some_iff.mpr ⟨hlt,rfl⟩
    have htext : textAt σ (u+(r+1)) = o.apply (textAt σ (u+r)) := at_next σ hlt
    rw [copyScript,hget]
    by_cases keep : keepsOp (decide (v ≤ u+r)) o = true
    · simp only [keep,if_true]
      have hstate : textAt (τ++[o]) (τ++[o]).length = textAt σ (u+(r+1)) := by
        rw [textAt,List.take_length,List.foldl_append]
        have he : runText [] τ = textAt σ (u+r) := by simpa [textAt] using ih.state
        exact (congrArg o.apply he).trans htext.symm
      have hprefix (i : ℕ) (hi : i ≤ τ.length) : textAt (τ++[o]) i = textAt τ i := by
        simp only [textAt,List.take_append_of_le_length hi]
      change ScriptFacts k σ u (r+1) (τ++[o])
      constructor
      · apply (valid_append [] τ [o]).mpr
        have hval := valid_next hv hlt
        have he : runText [] τ = textAt σ (u+r) := by simpa [textAt] using ih.state
        exact ⟨ih.valid, he ▸ ⟨hval,trivial⟩⟩
      · simpa using ih.loaded.trans (Nat.le_succ τ.length)
      · have hc : τ.length ≤ 2*prefixSize k σ u + r := ih.count
        simp; omega
      · intro i hi
        rw [List.getElem?_append_left (hi.trans_le ih.loaded)]
        exact ih.inserts i hi
      · exact hstate
      · intro i hi hlen
        by_cases h : i ≤ τ.length
        · change max (textAt (τ++[o]) i).length _ = _ ∨ _
          have he : prefixSize k (τ++[o]) i = prefixSize k τ i :=
            congrArg (fun t : List ℕ => max t.length (2^k)) (hprefix i h)
          rcases ih.sizes i hi h with heq | ⟨z,hz,hz',heq⟩
          · exact Or.inl (he.trans heq)
          · exact Or.inr ⟨z,hz,by omega,he.trans heq⟩
        · have he : i = (τ++[o]).length := by simp at hlen ⊢; omega
          exact Or.inr ⟨u+(r+1),by omega,le_rfl,he ▸ congrArg (fun t : List ℕ => max t.length (2^k)) hstate⟩
      · intro i hi
        by_cases h : i ≤ τ.length
        · rw [hprefix i h]; exact ih.lengthBound i h
        · have he : i = (τ++[o]).length := by simp at hi ⊢; omega
          rw [he,hstate]
          exact (le_max_left _ (2^k)).trans (size_bound k σ _ hr)
      · intro o' hm x hx
        rcases List.mem_append.mp hm with hm | hm
        · exact ih.wordBound _ hm _ hx
        · have he := List.mem_singleton.mp hm
          exact (original_word (List.mem_of_getElem? hget) (he ▸ hx)).trans (le_max_right _ _)
    · simp only [if_neg keep]
      have hsame : textAt σ (u+(r+1)) = textAt σ (u+r) := by
        rw [htext]
        cases hh : o <;> simp [hh,keepsOp,Op.apply] at keep ⊢
      exact { ih with
        count := ih.count.trans (by omega)
        state := ih.state.trans hsame.symm
        sizes := fun i hi hlen => (ih.sizes i hi hlen).imp_right
          (fun ⟨z,hz,hz',he⟩ => ⟨z,hz,by omega,he⟩) }
