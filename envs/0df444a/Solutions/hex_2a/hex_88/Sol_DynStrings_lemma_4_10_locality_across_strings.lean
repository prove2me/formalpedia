-- Prove2me | solution 1 for DynStrings.lemma_4_10_locality_across_strings
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T18:16:52.597053+00:00
-- url     : https://prove2.me/submissions/35c4b92f-28a4-4b21-a21c-44832fb98cea

import Theorems.hex_8a.hex_e2.Thm_DynStrings_fact_4_9_local_consistency

open DynStrings

variable {α : Type}

private theorem cuts_increasing (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    (cuts lt k w).Pairwise (· < ·) := by
  unfold cuts
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a : ℕ} :
    a ∈ cuts lt k w ↔ a ≤ w.length ∧ IsCut lt k w a := by
  classical
  simp [cuts]

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem frag_slice {β : Type} (w : List β) {s a b t : ℕ}
    (hs : s ≤ a) (hab : a ≤ b) (ht : b ≤ t) :
    frag (frag w s t) (a - s) (b - s) = frag w a b := by
  simp only [frag, List.drop_take, List.drop_drop, List.take_take]
  congr 2 <;> omega

variable [DecidableEq α]

private theorem group_sublist {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) : g.Sublist w := by
  have h := List.sublist_flatten_of_mem hg
  rwa [List.flatten_splitBy] at h

private theorem group_eq_head {w g : List (StrSym α)} {B A : StrSym α}
    (hg : B :: g ∈ w.splitBy (fun a b => decide (a = b))) (hA : A ∈ B :: g) : A = B := by
  have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
  rcases List.mem_cons.mp hA with h | h
  · exact h
  · exact ((List.pairwise_cons.mp hc.pairwise).1 A h).symm

private theorem frag_length {β : Type} (w : List β) {a b : ℕ} (hb : b ≤ w.length) :
    (frag w a b).length = b - a := by
  simp only [frag, List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb _)

private theorem frag_join {β : Type} (w : List β) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    frag w a b ++ frag w b c = frag w a c := by
  dsimp [frag]
  rw [show c - a = b - a + (c - b) by omega, List.take_add, List.drop_drop]
  rw [show a + (b - a) = b by omega]

omit [DecidableEq α] in
private theorem valL_eq_flatten (w : List (StrSym α)) :
    StrSym.valL w = (w.map StrSym.val).flatten := by
  induction w with
  | nil => rfl
  | cons A w ih => simp [StrSym.valL, ih]

omit [DecidableEq α] in
private theorem valL_append (u v : List (StrSym α)) :
    StrSym.valL (u ++ v) = StrSym.valL u ++ StrSym.valL v := by
  simp [valL_eq_flatten, List.flatten_append]

omit [DecidableEq α] in
private theorem valL_flatten (L : List (List (StrSym α))) :
    StrSym.valL L.flatten = (L.map StrSym.valL).flatten := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [valL_append, ih]

omit [DecidableEq α] in
private theorem valL_replicate (r : ℕ) (A : StrSym α) :
    StrSym.valL (List.replicate r A) = (List.replicate r A.val).flatten := by
  simp [valL_eq_flatten, List.map_replicate]

open Classical in
private noncomputable def runPiece (k : ℕ) : List (StrSym α) → List (StrSym α)
  | [] => []
  | A :: rest => if 2 ≤ (A :: rest).length ∧ Active k A
      then [.run A (A :: rest).length] else A :: rest

private theorem runPiece_preserves (k : ℕ) {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) :
    StrSym.valL (runPiece k g) = StrSym.valL g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [runPiece]
    split
    next _ =>
      have he : A :: g = List.replicate (A :: g).length A :=
        List.eq_replicate_of_mem (fun B hB => group_eq_head hg hB)
      have he' := congrArg StrSym.valL he
      rw [valL_replicate] at he'
      simpa [StrSym.valL, StrSym.val] using he'.symm
    next _ => rfl

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

private theorem val_runRound (k : ℕ) (w : List (StrSym α)) :
    StrSym.valL (runRound k w) = StrSym.valL w := by
  let G := w.splitBy (fun a b : StrSym α => decide (a = b))
  have h : StrSym.valL (runRound k w) = StrSym.valL G.flatten := by
    rw [runRound_as_flatMap]
    change StrSym.valL (G.flatMap (runPiece k)) = _
    rw [List.flatMap_def, valL_flatten, List.map_map, valL_flatten]
    congr 1
    apply List.map_congr_left
    intro g hg
    exact runPiece_preserves k hg
  simpa only [G, List.flatten_splitBy] using h

omit [DecidableEq α] in
private theorem cuts_endpoints (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    ∃ L : List ℕ, cuts lt k w = 0 :: L ∧ (0 :: L).getLast (by simp) = w.length := by
  have hzero : 0 ∈ cuts lt k w := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ cuts lt k w := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted := cuts_increasing lt k w
  cases heq : cuts lt k w with
  | nil => simp [heq] at hzero
  | cons c L =>
    rw [heq] at hzero hsorted hend
    have hc : c = 0 := by
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    subst c
    refine ⟨L, rfl, le_antisymm ?_ ?_⟩
    · exact (mem_cuts.mp (by rw [heq]; exact List.getLast_mem _)).1
    · rw [List.getLast_eq_getElem]
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hend
      have hj : (0 :: L).length - 1 < (0 :: L).length := by simp
      rcases eq_or_lt_of_le (show i ≤ (0 :: L).length - 1 by omega) with he | hi'
      · subst i
        exact hval.ge
      · exact hval ▸ (List.pairwise_iff_getElem.mp hsorted i ((0 :: L).length - 1) hi hj hi').le

omit [DecidableEq α] in
private theorem block_valid {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    a < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := congrArg Prod.snd heq
  have hp : L.Pairwise (· < ·) := cuts_increasing lt k w
  exact ⟨(congrArg₂ (· < ·) ha hb).mp
    (List.pairwise_iff_getElem.mp hp j (j + 1) hj' hlen (Nat.lt_succ_self _)),
    (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1⟩

private def blockRoot (w : List (StrSym α)) (p : ℕ × ℕ) : StrSym α :=
  if 2 ≤ p.2 - p.1 then .tuple (frag w p.1 p.2)
  else (frag w p.1 p.2).headD (.tuple [])

omit [DecidableEq α] in
private theorem block_as_map (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) :
    blockRound lt k w = (blockIntervals lt k w).map (blockRoot w) := by
  calc
    _ = (blockIntervals lt k w).flatMap (fun p => [blockRoot w p]) := by
      unfold blockRound
      apply List.flatMap_congr
      rintro ⟨a, b⟩ hp
      have ⟨hab, hb⟩ := block_valid hp
      dsimp [blockRoot]
      split
      next _ => rfl
      next h =>
        have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        simp [hx]
    _ = _ := by
      rw [List.flatMap_def]
      change ((blockIntervals lt k w).map ((fun c => [c]) ∘ blockRoot w)).flatten = _
      rw [← List.map_map, ← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem blockRoot_expands (w : List (StrSym α)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ w.length) :
    (blockRoot w (a, b)).val = StrSym.valL (frag w a b) := by
  dsimp [blockRoot]
  split
  next _ => rfl
  next h =>
    have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    simp [hx, StrSym.valL]

private theorem fragments_prefix {β : Type} (w : List β) {L : List ℕ}
    (hs : L.Pairwise (· < ·)) {j : ℕ} (hj : j < L.length) :
    (((L.zip L.tail).take j).map (fun p => frag w p.1 p.2)).flatten =
      frag w (L.headD 0) L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    cases j with
    | zero => simp [frag]
    | succ j =>
      cases L with
      | nil => simp at hj
      | cons b L =>
        have hj' : j < (b :: L).length := Nat.lt_of_succ_lt_succ hj
        have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have htail := (List.pairwise_cons.mp hs).2
        have hbc : b ≤ (b :: L)[j] := by
          cases j with
          | zero => simp
          | succ j =>
            have hh : (b :: L)[j + 1] ∈ L := by simp
            exact ((List.pairwise_cons.mp htail).1 _ hh).le
        simp only [List.tail_cons, List.zip_cons_cons, List.take_succ_cons, List.map_cons,
          List.flatten_cons, List.headD_cons, List.getElem_cons_succ]
        have hh := ih htail hj'
        simp only [List.tail_cons, List.headD_cons] at hh
        rw [hh]
        exact frag_join w hab.le hbc

omit [DecidableEq α] in
private theorem block_prefix (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) {j : ℕ} (hj : j < (cuts lt k w).length) :
    StrSym.valL ((blockRound lt k w).take j) =
      StrSym.valL (w.take (cuts lt k w)[j]) := by
  classical
  let L := cuts lt k w
  have hL : L.Pairwise (· < ·) := cuts_increasing lt k w
  have hfirst : L.headD 0 = 0 := by
    obtain ⟨rest, heq, _⟩ := cuts_endpoints lt k w
    simp [L, heq]
  have hflat := fragments_prefix w hL hj
  rw [hfirst] at hflat
  rw [block_as_map, ← List.map_take, valL_eq_flatten, List.map_map]
  change (((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w)).flatten = _
  have heq : ((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w) =
      ((L.zip L.tail).take j).map (fun p => StrSym.valL (frag w p.1 p.2)) := by
    apply List.map_congr_left
    rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := block_valid (List.mem_of_mem_take h)
    exact blockRoot_expands w hab hb
  rw [heq]
  change (((L.zip L.tail).take j).map (StrSym.valL ∘ fun p => frag w p.1 p.2)).flatten = _
  rw [← List.map_map, ← valL_flatten, hflat]
  simp [frag, L]

omit [DecidableEq α] in
private theorem val_blockRound (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) : StrSym.valL (blockRound lt k w) = StrSym.valL w := by
  obtain ⟨L, hL, hl⟩ := cuts_endpoints lt k w
  have hne : cuts lt k w ≠ [] := by simp [hL]
  have hlen : (blockRound lt k w).length = (cuts lt k w).length - 1 := by
    rw [block_as_map, blockIntervals, List.length_map, List.length_zip, hL]
    simp
  have hj : (blockRound lt k w).length < (cuts lt k w).length := by
    rw [hL] at hlen ⊢
    simp at hlen ⊢
    omega
  have hlast : (cuts lt k w).getLast hne = w.length := by simpa [hL] using hl
  have hidx : (cuts lt k w)[(blockRound lt k w).length] = w.length := calc
    _ = (cuts lt k w).getLast hne :=
      by simp only [List.getLast_eq_getElem, hlen]
    _ = _ := hlast
  have h := block_prefix lt k w hj
  simpa only [List.take_length, hidx] using h

private theorem val_level (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : StrSym.valL (level lt X k) = X := by
  induction k with
  | zero =>
    rw [level]
    induction X with
    | nil => rfl
    | cons a X ih => simp [StrSym.valL, StrSym.val, ih]
  | succ k ih =>
    rw [level, DynStrings.round]
    split
    · rw [val_runRound, ih]
    · rw [val_blockRound, ih]

omit [DecidableEq α] in
private theorem mem_len_le_valL {w : List (StrSym α)} {A : StrSym α} (hA : A ∈ w) :
    A.len ≤ (StrSym.valL w).length := by
  rw [StrSym.len, valL_eq_flatten]
  exact (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨A, hA, rfl⟩)).length_le

private theorem level_len_pos (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ level lt X k, 0 < A.len := by
  induction k with
  | zero =>
    intro A hA
    rw [level] at hA
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
    simp [StrSym.len, StrSym.val]
  | succ k ih =>
    intro A hA
    rw [level, DynStrings.round] at hA
    split at hA
    next _ =>
      obtain ⟨g, hg, hgA⟩ := List.mem_flatMap.mp hA
      have hs := group_sublist hg
      cases g with
      | nil => simp at hgA
      | cons B g =>
        dsimp only at hgA
        split at hgA
        next hc =>
          simp only [List.mem_singleton] at hgA
          subst A
          have hB := ih B (hs.subset (by simp))
          have hm : B.val ∈ List.replicate (B :: g).length B.val := by simp
          exact hB.trans_le (List.sublist_flatten_of_mem hm).length_le
        next _ => exact ih A (hs.subset hgA)
    next _ =>
      obtain ⟨⟨a, b⟩, hab, hp⟩ := List.mem_flatMap.mp hA
      dsimp only at hp
      split at hp
      next _ =>
        simp only [List.mem_singleton] at hp
        subst A
        obtain ⟨hab', hb⟩ := block_valid hab
        have hlen : 0 < (frag (level lt X k) a b).length := by
          rw [frag_length _ hb]
          omega
        let B := (frag (level lt X k) a b)[0]'hlen
        have hm : B ∈ frag (level lt X k) a b := List.getElem_mem hlen
        exact (ih B (mem_of_mem_frag hm)).trans_le (mem_len_le_valL hm)
      next _ => exact ih A (mem_of_mem_frag hp)

private theorem bnd_step (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k i : ℕ) (hi : i < (level lt X k).length) :
    bnd lt X k (i + 1) = bnd lt X k i + ((level lt X k)[i]).len := by
  unfold bnd
  rw [List.take_succ_eq_append_getElem hi, valL_append, List.length_append]
  simp [StrSym.valL, StrSym.len]

private theorem bnd_strict (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ (level lt X k).length) :
    bnd lt X k i < bnd lt X k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < (level lt X k).length := by omega
    have hstep := bnd_step lt X k j hj'
    have hpos := level_len_pos lt X k _ (List.getElem_mem hj')
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h
    · omega
    · have hprev := ih h (by omega)
      omega

private theorem bnd_order (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) :
    bnd lt X k i ≤ bnd lt X k j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! hh
    exact (not_lt_of_ge h) (bnd_strict lt X k hh hi)
  · intro h
    rcases eq_or_lt_of_le h with rfl | hh
    · rfl
    · exact (bnd_strict lt X k hh hj).le

private theorem bnd_full (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : bnd lt X k (level lt X k).length = X.length := by
  simp [bnd, val_level]

private def HeadPaused (k : ℕ) (v : List (StrSym α)) : Prop :=
  ∃ A, v.head? = some A ∧ ¬ Active k A

private def LastPaused (k : ℕ) (u : List (StrSym α)) : Prop :=
  ∃ A, u.getLast? = some A ∧ ¬ Active k A

omit [DecidableEq α] in
private theorem cut_append_left_iff (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (u v : List (StrSym α)) {i : ℕ} (hi : 0 < i) (hiu : i < u.length) :
    IsCut lt k (u ++ v) i ↔ IsCut lt k u i := by
  have hL : i < (u ++ v).length := by simp only [List.length_append]; omega
  have hi1 : i - 1 < u.length := by omega
  have hi2 : i - 2 < u.length := by omega
  simp only [IsCut, Nat.ne_of_gt hi, Nat.ne_of_lt hiu, Nat.ne_of_lt hL, false_or,
    hi, hiu, hL, true_and, List.getElem?_append_left hiu, List.getElem?_append_left hi1,
    List.getElem?_append_left hi2]

omit [DecidableEq α] in
private theorem join_is_cut (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (u v : List (StrSym α)) (hu : 0 < u.length) (hv : 0 < v.length)
    (hp : LastPaused k u ∨ HeadPaused k v) : IsCut lt k (u ++ v) u.length := by
  have hlt : u.length < (u ++ v).length := by simpa
  refine Or.inr (Or.inr ⟨hu, hlt, ?_⟩)
  rcases hp with ⟨A, hA, hp⟩ | ⟨A, hA, hp⟩
  · exact Or.inl ⟨A, by
      rw [List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      exact hA, hp⟩
  · exact Or.inr (Or.inl ⟨A, by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, ← List.head?_eq_getElem?]
      exact hA, hp⟩)

omit [DecidableEq α] in
private theorem cut_append_right_iff (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hu : 0 < u.length)
    (hp : LastPaused k u ∨ HeadPaused k v) {i : ℕ} (hi : 0 < i) (hiv : i < v.length) :
    IsCut lt k (u ++ v) (u.length + i) ↔ IsCut lt k v i := by
  have hl : u.length + i < (u ++ v).length := by simp [hiv]
  have h₀ : (u ++ v)[u.length + i]? = v[i]? := by
    rw [List.getElem?_append_right (by omega)]
    simp
  have h₁ : (u ++ v)[u.length + i - 1]? = v[i - 1]? := by
    rw [List.getElem?_append_right (by omega)]
    congr 1
    omega
  have hni : 0 < u.length + i := by omega
  simp only [IsCut, Nat.ne_of_gt hi, Nat.ne_of_lt hiv, Nat.ne_of_gt hni,
    Nat.ne_of_lt hl, false_or, hi, hiv, hl, hni, true_and, h₀, h₁]
  by_cases hi₂ : 1 < i
  · have h₂ : (u ++ v)[u.length + i - 2]? = v[i - 2]? := by
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega
    simp only [hi₂, show 1 < u.length + i by omega, h₂, true_and]
  · have he : i = 1 := by omega
    subst i
    simp only [Nat.sub_self, lt_self_iff_false, false_and, or_false]
    rcases hp with ⟨A, hA, hpa⟩ | ⟨B, hB, hpb⟩
    · constructor
      · intro h
        rcases h with hz | hz | ⟨_, D, B, C, hD, hB, _, hBD, _⟩
        · exact Or.inl hz
        · exact Or.inr hz
        · by_cases hact : Active k B
          · have hlast : (u ++ v)[u.length + 1 - 2]? = some A := by
              rw [List.getElem?_append_left (by omega)]
              rw [show u.length + 1 - 2 = u.length - 1 by omega, ← List.getLast?_eq_getElem?]
              exact hA
            have heq : D = A := Option.some.inj (hD.symm.trans hlast)
            subst D
            let inst : IsStrictTotalOrder (StrSym α) (lt k) := hlt.strictTotal _ hk hk₂
            exact (asymm hBD (hlt.pausedFirst k hk hk₂ A B hpa hact)).elim
          · exact Or.inl ⟨B, hB, hact⟩
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rw [List.head?_eq_getElem?] at hB
      have hex : ∃ B, v[0]? = some B ∧ ¬ Active k B := ⟨B, hB, hpb⟩
      exact ⟨fun _ => Or.inl hex, fun _ => Or.inl hex⟩

omit [DecidableEq α] in
private theorem cuts_append (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hu : 0 < u.length) (hv : 0 < v.length)
    (hp : LastPaused k u ∨ HeadPaused k v) :
    cuts lt k (u ++ v) = cuts lt k u ++ ((cuts lt k v).tail.map (u.length + ·)) := by
  obtain ⟨R, hR, _⟩ := cuts_endpoints lt k v
  have hs : (0 :: R).Pairwise (· < ·) := hR ▸ cuts_increasing lt k v
  have hpos (i : ℕ) (hi : i ∈ R) : 0 < i := (List.pairwise_cons.mp hs).1 i hi
  have hLeft (i : ℕ) (hi : i ≤ u.length) : IsCut lt k (u ++ v) i ↔ IsCut lt k u i := by
    by_cases h₀ : i = 0
    · subst i
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    by_cases he : i = u.length
    · subst i
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => join_is_cut lt k u v hu hv hp⟩
    · exact cut_append_left_iff lt k u v (by omega) (by omega)
  have hRight (i : ℕ) (h₀ : 0 < i) (hi : i ≤ v.length) :
      IsCut lt k (u ++ v) (u.length + i) ↔ IsCut lt k v i := by
    by_cases he : i = v.length
    · subst i
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr (Or.inl List.length_append.symm)⟩
    · exact cut_append_right_iff lt hlt hk hk₂ u v hu hp h₀ (by omega)
  rw [hR, List.tail_cons]
  apply (cuts_increasing lt k (u ++ v)).eq_of_mem_iff
  · apply List.pairwise_append.mpr
    refine ⟨cuts_increasing lt k u, ?_, ?_⟩
    · exact List.pairwise_map.mpr ((List.pairwise_cons.mp hs).2.imp (by omega))
    · intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      have := (mem_cuts.mp ha).1
      have := hpos i hi
      omega
  · intro z
    simp only [mem_cuts, List.mem_append, List.mem_map]
    constructor
    · intro ⟨hz, hzc⟩
      by_cases h : z ≤ u.length
      · exact Or.inl ⟨h, (hLeft _ h).1 hzc⟩
      · let i := z - u.length
        have hz' : u.length + i = z := by dsimp [i]; omega
        have hi : i ≤ v.length := by dsimp [i]; simp only [List.length_append] at hz; omega
        have hi₀ : 0 < i := by dsimp [i]; omega
        have hmem : i ∈ cuts lt k v := mem_cuts.mpr ⟨hi, (hRight i hi₀ hi).1 (hz'.symm ▸ hzc)⟩
        rw [hR] at hmem
        exact Or.inr ⟨i, (List.mem_cons.mp hmem).resolve_left hi₀.ne', hz'⟩
    · rintro (⟨hz, hc⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨by simp only [List.length_append]; omega, (hLeft _ hz).2 hc⟩
      · have hmem : i ∈ cuts lt k v := by rw [hR]; exact List.mem_cons_of_mem _ hi
        obtain ⟨hi₁, hi₂⟩ := mem_cuts.mp hmem
        exact ⟨by simp [hi₁], (hRight i (hpos i hi) hi₁).2 hi₂⟩

private theorem zip_tail_append {L R : List ℕ} {x : ℕ} (hx : L.getLast? = some x) :
    (L ++ R).zip (L ++ R).tail = L.zip L.tail ++ (x :: R).zip R := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    cases L with
    | nil =>
      have hx' : a = x := by simpa using hx
      subst x
      simp
    | cons b L =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.cons_append]
      have hh := ih (by simpa using hx)
      exact congrArg ((a, b) :: ·) hh

omit [DecidableEq α] in
private theorem blocks_append (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hu : 0 < u.length) (hv : 0 < v.length)
    (hp : LastPaused k u ∨ HeadPaused k v) :
    blockIntervals lt k (u ++ v) =
      blockIntervals lt k u ++ (blockIntervals lt k v).map
        (fun p => (u.length + p.1, u.length + p.2)) := by
  obtain ⟨R, hR, _⟩ := cuts_endpoints lt k v
  obtain ⟨L, hL, hlast⟩ := cuts_endpoints lt k u
  have huLast : (cuts lt k u).getLast? = some u.length := by
    rw [hL, List.getLast?_eq_some_getLast (by simp), hlast]
  unfold blockIntervals
  rw [cuts_append lt hlt hk hk₂ u v hu hv hp, zip_tail_append huLast, hR, List.tail_cons]
  congr 1
  have hcons : u.length :: R.map (u.length + ·) = (0 :: R).map (u.length + ·) := by simp
  rw [hcons, List.zip_map]
  rfl

omit [DecidableEq α] in
private theorem frag_left_append {β : Type} (u v : List β) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ u.length) : frag (u ++ v) a b = frag u a b := by
  unfold frag
  rw [List.drop_append_of_le_length (hab.trans hb), List.take_append_of_le_length]
  simpa only [List.length_drop] using Nat.sub_le_sub_right hb a

private theorem frag_right_append {β : Type} (u v : List β) (a b : ℕ) :
    frag (u ++ v) (u.length + a) (u.length + b) = frag v a b := by
  unfold frag
  rw [← List.drop_drop, List.drop_left, Nat.add_sub_add_left]

omit [DecidableEq α] in
private theorem blockRound_append (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (u v : List (StrSym α)) (hp : LastPaused k u ∨ HeadPaused k v) :
    blockRound lt k (u ++ v) = blockRound lt k u ++ blockRound lt k v := by
  have hnil : blockRound lt k [] = [] := by
    classical
    simp [blockRound, blockIntervals, cuts, IsCut]
  rcases eq_or_ne u [] with rfl | hu
  · simp [hnil]
  rcases eq_or_ne v [] with rfl | hv
  · simp [hnil]
  simp only [block_as_map]
  rw [blocks_append lt hlt hk hk₂ u v (List.length_pos_iff.mpr hu) (List.length_pos_iff.mpr hv) hp,
    List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := block_valid h
    simp only [blockRoot, frag_left_append u v hab.le hb]
  · apply List.map_congr_left
    rintro ⟨a, b⟩ _
    simp only [Function.comp_apply, blockRoot, Nat.add_sub_add_left, frag_right_append]

private theorem runRound_append (k : ℕ) (u v : List (StrSym α))
    (h : ∀ A ∈ u.getLast?, ∀ B ∈ v.head?, A ≠ B) :
    runRound k (u ++ v) = runRound k u ++ runRound k v := by
  classical
  unfold runRound
  rw [List.splitBy_append (fun A hA B hB => decide_eq_false (h A hA B hB)),
    List.flatMap_append]

private theorem runRound_single (k : ℕ) (A : StrSym α) :
    runRound k [A] = [A] := by
  simp [runRound, List.splitBy, List.splitBy.loop]

omit [DecidableEq α] in
private theorem blockRound_single (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (A : StrSym α) : blockRound lt k [A] = [A] := by
  classical
  simp [blockRound, blockIntervals, cuts, IsCut, List.range_succ, frag]

private theorem runRound_replicate (k n : ℕ) (A : StrSym α) (hn : 2 ≤ n) (ha : Active k A) :
    runRound k (List.replicate n A) = [.run A n] := by
  classical
  have hp : (List.replicate n A).Pairwise Eq := by simp
  have hc : (List.replicate n A).IsChain (fun a b => decide (a = b) = true) :=
    hp.isChain.imp (by intro A B h; simp [h])
  have hne : List.replicate n A ≠ [] := by simp [show n ≠ 0 by omega]
  unfold runRound
  rw [List.splitBy_of_isChain hne hc, List.flatMap_singleton]
  cases n with
  | zero => omega
  | succ n => simp [List.replicate_succ, hn, ha]

omit [DecidableEq α] in
private theorem expansion_length_run (a : α) (n : ℕ) :
    (StrSym.run (.term a) n).len = n := by
  simp [StrSym.len, StrSym.val]

omit [DecidableEq α] in
private theorem ell_mono : Monotone ell := by
  intro i j hij
  unfold ell
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

omit [DecidableEq α] in
private theorem ell_at_least (k : ℕ) : (3 / 4 : ℝ) ≤ ell k := by
  have he : ell 0 = (3 / 4 : ℝ) := by norm_num [ell]
  rw [← he]
  exact ell_mono (Nat.zero_le _)

omit [DecidableEq α] in
private theorem separator_letter [Nontrivial α] (entry : Option α) :
    ∃ a : α, entry ≠ some a := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  by_cases he : entry = some a
  · exact ⟨b, by simpa [he] using hab⟩
  · exact ⟨a, he⟩

private def separatorText (a b : α) (n : ℕ) : List α :=
  List.replicate n a ++ if a = b then [] else List.replicate n b

private def separatorWord (a b : α) (n : ℕ) : List (StrSym α) :=
  [.run (.term a) n] ++ if a = b then [] else [.run (.term b) n]

private theorem separatorText_ends (a b : α) {n : ℕ} (hn : 0 < n) :
    (separatorText a b n).head? = some a ∧ (separatorText a b n).getLast? = some b := by
  unfold separatorText
  by_cases he : a = b
  · subst b
    simp [List.head?_replicate, List.getLast?_replicate, hn.ne']
  · simp [he, List.head?_append, List.getLast?_append, List.head?_replicate,
      List.getLast?_replicate, hn.ne']

private theorem separatorWord_ends (a b : α) (n : ℕ) :
    (separatorWord a b n).head? = some (.run (.term a) n) ∧
      (separatorWord a b n).getLast? = some (.run (.term b) n) := by
  unfold separatorWord
  by_cases he : a = b
  · subst b
    simp
  · simp [he]

private theorem separator_run_stays (k n : ℕ) (a b : α) :
    runRound k (separatorWord a b n) = separatorWord a b n := by
  unfold separatorWord
  by_cases he : a = b
  · simp [he, runRound_single]
  · rw [if_neg he, runRound_append]
    · simp [runRound_single]
    · intro A hA B hB
      simp only [List.getLast?_singleton, Option.mem_some_iff, List.head?_singleton] at hA hB
      subst A B
      simpa using he

private theorem separator_block_stays (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hk : Even k) (hk₂ : 2 ≤ k)
    (a b : α) (n : ℕ) (h : ell k < (n : ℝ)) :
    blockRound lt k (separatorWord a b n) = separatorWord a b n := by
  unfold separatorWord
  by_cases he : a = b
  · simp [he, blockRound_single]
  · rw [if_neg he, blockRound_append lt hlt hk hk₂]
    · simp [blockRound_single]
    · exact Or.inr ⟨_, rfl, by
        unfold Active
        rw [expansion_length_run]
        exact not_le_of_gt h⟩

private theorem parse_separator_first (lt : ℕ → StrSym α → StrSym α → Prop)
    (a b : α) (n : ℕ) (hn : 2 ≤ n) :
    level lt (separatorText a b n) 1 = separatorWord a b n := by
  have ha (c : α) : Active 1 (StrSym.term c) := by norm_num [Active, ell, StrSym.len, StrSym.val]
  rw [level, DynStrings.round, if_pos (by decide), level]
  unfold separatorText separatorWord
  by_cases h : a = b
  · simp only [h, if_true, List.append_nil, List.map_replicate]
    exact runRound_replicate 1 n _ hn (ha b)
  · simp only [h, if_false, List.map_append, List.map_replicate]
    rw [runRound_append]
    · rw [runRound_replicate 1 n _ hn (ha a), runRound_replicate 1 n _ hn (ha b)]
    · intro A hA B hB
      have hn₀ : n ≠ 0 := by omega
      simp only [List.getLast?_replicate, List.head?_replicate, hn₀, if_false,
        Option.mem_some_iff] at hA hB
      subst A B
      simpa using h

private theorem level_first (lt : ℕ → StrSym α → StrSym α → Prop) (X : List α) :
    level lt X 1 = runRound 1 (X.map StrSym.term) := by
  rw [level, DynStrings.round, if_pos (by decide), level]

private theorem embed_levels (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    [Nontrivial α] (U V : List α) (k : ℕ) :
    ∃ D : List α, ∃ G : List (StrSym α),
      level lt ((U ++ D) ++ V) k = (level lt U k ++ G) ++ level lt V k := by
  by_cases hk₀ : k = 0
  · subst k
    exact ⟨[], [], by simp [level]⟩
  obtain ⟨a, ha⟩ := separator_letter (U.getLast?)
  obtain ⟨b, hb⟩ := separator_letter (V.head?)
  let n := U.length + V.length + ⌈ell k⌉₊ + 2
  let D := separatorText a b n
  let G := separatorWord a b n
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hU : U.length < n := by dsimp [n]; omega
  have hV : V.length < n := by dsimp [n]; omega
  have hnell : ell k < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.le_ceil (ell k), Nat.cast_nonneg (α := ℝ) U.length,
      Nat.cast_nonneg (α := ℝ) V.length]
  have hDhead : D.head? = some a := (separatorText_ends a b (by omega)).1
  have hDlast : D.getLast? = some b := (separatorText_ends a b (by omega)).2
  have hGhead : G.head? = some (.run (.term a) n) := (separatorWord_ends a b n).1
  have hGlast : G.getLast? = some (.run (.term b) n) := (separatorWord_ends a b n).2
  have hAt (t : ℕ) (ht : t ≤ k) :
      t = 0 ∨ level lt ((U ++ D) ++ V) t = (level lt U t ++ G) ++ level lt V t := by
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      right
      by_cases ht₀ : t = 0
      · subst t
        have hUD : ∀ A ∈ (U.map StrSym.term).getLast?, ∀ B ∈ (D.map StrSym.term).head?, A ≠ B := by
          intro A hA B hB
          rw [List.getLast?_map] at hA
          rw [List.head?_map, hDhead, Option.map_some] at hB
          obtain ⟨c, hc, rfl⟩ := Option.mem_map.mp hA
          have hB' := Option.mem_some_iff.mp hB
          subst B
          intro he
          have hca : c = a := StrSym.term.inj he
          exact ha (hca ▸ hc)
        have hDV : ∀ A ∈ ((U ++ D).map StrSym.term).getLast?, ∀ B ∈ (V.map StrSym.term).head?, A ≠ B := by
          intro A hA B hB
          rw [List.getLast?_map, List.getLast?_append, hDlast] at hA
          rw [List.head?_map] at hB
          simp only [Option.some_or, Option.map_some, Option.mem_some_iff] at hA
          subst A
          obtain ⟨c, hc, rfl⟩ := Option.mem_map.mp hB
          intro he
          have hbc : b = c := StrSym.term.inj he
          exact hb (hbc.symm ▸ hc)
        change level lt ((U ++ D) ++ V) 1 = (level lt U 1 ++ G) ++ level lt V 1
        rw [level_first, List.map_append, runRound_append _ _ _ hDV,
          List.map_append, runRound_append _ _ _ hUD, ← level_first, ← level_first, ← level_first]
        rw [parse_separator_first lt a b n hn]
      · obtain hzero | he := ih (by omega)
        · contradiction
        have hGuard : ell (t + 1) < (n : ℝ) := (ell_mono ht).trans_lt hnell
        rw [level, he]
        by_cases ho : (t + 1) % 2 = 1
        · simp only [DynStrings.round, ho, if_true, level]
          have hUG : ∀ A ∈ (level lt U t).getLast?, ∀ B ∈ G.head?, A ≠ B := by
            intro A hA B hB
            rw [hGhead, Option.mem_some_iff] at hB
            subst B
            have hh := mem_len_le_valL (List.mem_of_mem_getLast? hA)
            rw [val_level] at hh
            intro he
            rw [he, expansion_length_run] at hh
            omega
          have hGV : ∀ A ∈ ((level lt U t) ++ G).getLast?, ∀ B ∈ (level lt V t).head?, A ≠ B := by
            intro A hA B hB
            rw [List.getLast?_append, hGlast, Option.some_or, Option.mem_some_iff] at hA
            subst A
            have hh := mem_len_le_valL (List.mem_of_mem_head? hB)
            rw [val_level] at hh
            intro he
            rw [← he, expansion_length_run] at hh
            omega
          rw [runRound_append _ _ _ hGV, runRound_append _ _ _ hUG, separator_run_stays]
        · have hEven : Even (t + 1) := Nat.even_iff.mpr (by omega)
          have ht₂ : 2 ≤ t + 1 := by omega
          have hHead : HeadPaused (t + 1) G := ⟨_, hGhead, by
            unfold Active
            rw [expansion_length_run]
            exact not_le_of_gt hGuard⟩
          have hLast : LastPaused (t + 1) ((level lt U t) ++ G) := ⟨_, by
            rw [List.getLast?_append, hGlast, Option.some_or], by
            unfold Active
            rw [expansion_length_run]
            exact not_le_of_gt hGuard⟩
          simp only [DynStrings.round, ho, if_false, level]
          rw [blockRound_append lt hlt hEven ht₂ _ _ (Or.inl hLast),
            blockRound_append lt hlt hEven ht₂ _ _ (Or.inr hHead),
            separator_block_stays lt hlt hEven ht₂ a b n hGuard]
  exact ⟨D, G, (hAt k le_rfl).resolve_left hk₀⟩

-- Transfer a single boundary and a single phrase using the two embeddings.
private theorem locality_of_embedding (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (U V D : List α) (G : List (StrSym α)) (k : ℕ)
    (hemb : level lt ((U ++ D) ++ V) k = (level lt U k ++ G) ++ level lt V k)
    {p q p' q' r : ℕ} (hpq : p ≤ q) (hpq' : p' ≤ q') (hlen : q - p = q' - p')
    (hr : ⌊8 * ell k⌋₊ ≤ r) (hp : 2 * r ≤ p) (hq : q + r ≤ U.length)
    (hp' : 2 * r ≤ p') (hq' : q' + r ≤ V.length)
    (hctx : frag U (p - 2 * r) (q + r) = frag V (p' - 2 * r) (q' + r)) :
    (q ∈ boundaries lt U k → q' ∈ boundaries lt V k) ∧
      ∀ A, IsPhrase lt U k p q A → IsPhrase lt V k p' q' A := by
  let W := (U ++ D) ++ V
  let P := level lt U k ++ G
  let u := level lt U k
  let v := level lt V k
  let o := (U ++ D).length
  have hlevel : level lt W k = P ++ v := hemb
  have hprefix : (StrSym.valL P).length = o := by
    have h := congrArg List.length (val_level lt W k)
    rw [hlevel, valL_append, val_level] at h
    simp only [List.length_append, W] at h
    dsimp [o]
    simp only [List.length_append]
    omega
  have hleft (i : ℕ) (hi : i ≤ u.length) : bnd lt W k i = bnd lt U k i := by
    unfold bnd
    rw [hlevel, List.take_append_of_le_length (hi.trans (by simp [P, u])),
      List.take_append_of_le_length hi]
  have hright (i : ℕ) : bnd lt W k (P.length + i) = o + bnd lt V k i := by
    unfold bnd
    rw [hlevel, List.take_append, Nat.add_sub_cancel_left, List.take_of_length_le (by omega),
      valL_append, List.length_append, hprefix]
  have hleft_get (i : ℕ) (hi : i < u.length) :
      (level lt W k)[i]? = u[i]? := by
    rw [hlevel, List.getElem?_append_left (hi.trans_le (by simp [P, u])),
      List.getElem?_append_left hi]
  have hright_get (i : ℕ) :
      (level lt W k)[P.length + i]? = v[i]? := by
    rw [hlevel, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have hextract (j x : ℕ) (hj : j ≤ (level lt W k).length) (he : bnd lt W k j = o + x) :
      ∃ i ≤ v.length, j = P.length + i ∧ bnd lt V k i = x := by
    have hpLen : P.length ≤ (level lt W k).length := by
      rw [hlevel]
      simpa only [List.length_append] using Nat.le_add_right P.length v.length
    have h0 : bnd lt W k P.length = o := by simpa [bnd, StrSym.valL] using hright 0
    have hP : P.length ≤ j := (bnd_order lt W k hpLen hj).mp (by omega)
    let i := j - P.length
    have hi : i ≤ v.length := by rw [hlevel, List.length_append] at hj; dsimp [i]; omega
    have hj' : j = P.length + i := by dsimp [i]; omega
    have hh := hright i
    rw [← hj', he] at hh
    exact ⟨i, hi, hj', by omega⟩
  have hctxW : frag W (q - (q - p) - 2 * r) (q + r) =
      frag W (o + q' - (q - p) - 2 * r) (o + q' + r) := by
    rw [show q - (q - p) = p by omega,
      show o + q' - (q - p) - 2 * r = o + (p' - 2 * r) by omega,
      show o + q' + r = o + (q' + r) by omega]
    dsimp only [W, o]
    rw [frag_left_append (U ++ D) V (by omega) (by simp only [List.length_append]; omega),
      frag_left_append U D (by omega) hq, frag_right_append (U ++ D) V]
    exact hctx
  have hW := fact_4_9_local_consistency W lt hlt k (q - p) r hr q (o + q')
    (by omega) (by dsimp [W]; simp only [List.length_append]; omega) (by omega)
    (by dsimp [W, o]; simp only [List.length_append]; omega) hctxW
  constructor
  · intro hqU
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hqU
    have hi' : i ≤ u.length := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hiW : i < (level lt W k).length + 1 := by
      rw [hlevel, List.length_append]
      apply Nat.lt_succ_of_le
      exact hi'.trans (by
        change u.length ≤ (u ++ G).length + v.length
        simp only [List.length_append]
        omega)
    have hqW : q ∈ boundaries lt W k := Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hiW, (hleft i hi').trans hij⟩
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (hW.1 hqW)
    obtain ⟨i', hi', _, he'⟩ := hextract j _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he
    exact Finset.mem_image.mpr ⟨i', Finset.mem_range.mpr (Nat.lt_succ_of_le hi'), he'⟩
  · intro A hA
    obtain ⟨i, hi, hpU, hqU⟩ := hA
    have hi' : i < u.length := (List.getElem?_eq_some_iff.mp hi).1
    have hph : IsPhrase lt W k (q - (q - p)) q A := by
      refine ⟨i, (hleft_get i hi').trans hi, ?_, (hleft (i + 1) hi').trans hqU⟩
      rw [hleft i hi'.le, hpU]
      omega
    obtain ⟨j, hj, hpW, hqW⟩ := hW.2 A hph
    have hj' : j < (level lt W k).length := (List.getElem?_eq_some_iff.mp hj).1
    have hp'' : bnd lt W k j = o + p' := hpW.trans (by omega)
    obtain ⟨i', hi', he, hpV⟩ := hextract j p' hj'.le hp''
    have hget : v[i']? = some A := (hright_get i').symm.trans (he ▸ hj)
    have hi'' : i' < v.length := (List.getElem?_eq_some_iff.mp hget).1
    have hqV : bnd lt V k (i' + 1) = q' := by
      have hh := hright (i' + 1)
      rw [he, Nat.add_assoc] at hqW
      omega
    exact ⟨i', hget, hpV, hqV⟩

private theorem round_small_fixed (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) (h : w.length ≤ 1) : DynStrings.round lt k w = w := by
  classical
  cases w with
  | nil =>
    simp [DynStrings.round, runRound, List.splitBy, blockRound, blockIntervals, cuts, IsCut]
  | cons A w =>
    cases w with
    | nil => simp [DynStrings.round, runRound_single, blockRound_single]
    | cons B w => simp at h

private theorem unary_level_small [Subsingleton α] (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) (hk : 0 < k) : (level lt X k).length ≤ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      change (level lt X 1).length ≤ 1
      rw [level_first]
      cases X with
      | nil => simp [runRound, List.splitBy]
      | cons a X =>
        have he : ((a :: X).map StrSym.term) = List.replicate (a :: X).length (.term a) := by
          have hr := List.eq_replicate_of_mem (l := (a :: X).map StrSym.term)
            (a := StrSym.term a) (by
              intro B hB
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
              exact congrArg StrSym.term (Subsingleton.elim b a))
          simpa only [List.length_map] using hr
        rw [he]
        by_cases hlen : 2 ≤ (a :: X).length
        · have hact : Active 1 (.term a) := by norm_num [Active, ell, StrSym.len, StrSym.val]
          rw [runRound_replicate 1 _ _ hlen hact]
          simp
        · have he : (a :: X).length = 1 := by simp only [List.length_cons] at *; omega
          simp [he, runRound_single]
    · rw [level, round_small_fixed lt _ _ (ih (Nat.pos_of_ne_zero h))]
      exact ih (Nat.pos_of_ne_zero h)

private theorem no_inner_boundary (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) (hs : (level lt X k).length ≤ 1)
    {q : ℕ} (h₀ : 0 < q) (hq : q < X.length) : q ∉ boundaries lt X k := by
  intro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have hi' : i ≤ (level lt X k).length := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases h₁ : i = 0
  · simp [h₁, bnd, StrSym.valL] at he
    omega
  · have heq : i = (level lt X k).length := by omega
    rw [heq, bnd_full] at he
    omega

private theorem locality_between (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    (U V : List α) (k : ℕ)
    {p q p' q' r : ℕ} (hpq : p ≤ q) (hpq' : p' ≤ q') (hlen : q - p = q' - p')
    (hr : ⌊8 * ell k⌋₊ ≤ r) (hp : 2 * r ≤ p) (hq : q + r ≤ U.length)
    (hp' : 2 * r ≤ p') (hq' : q' + r ≤ V.length)
    (hctx : frag U (p - 2 * r) (q + r) = frag V (p' - 2 * r) (q' + r)) :
    (q ∈ boundaries lt U k → q' ∈ boundaries lt V k) ∧
      ∀ A, IsPhrase lt U k p q A → IsPhrase lt V k p' q' A := by
  by_cases hk₀ : k = 0
  · subst k
    have he : level lt ((U ++ []) ++ V) 0 = (level lt U 0 ++ []) ++ level lt V 0 := by
      simp [level]
    exact locality_of_embedding lt hlt U V [] [] 0 he hpq hpq' hlen hr hp hq hp' hq' hctx
  rcases subsingleton_or_nontrivial α with hs | hn
  · let inst : Subsingleton α := hs
    have hsmall := unary_level_small lt U k (Nat.pos_of_ne_zero hk₀)
    have h1 : 1 ≤ ⌊8 * ell k⌋₊ := Nat.le_floor (by
      push_cast
      linarith [ell_at_least k])
    have hr' : 0 < r := h1.trans hr
    have hno := no_inner_boundary lt U k hsmall (q := q) (by omega) (by omega)
    refine ⟨fun h => (hno h).elim, ?_⟩
    intro A hA
    obtain ⟨i, hi, _, he⟩ := hA
    have hi' := (List.getElem?_eq_some_iff.mp hi).1
    exact (hno (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), he⟩)).elim
  · let inst : Nontrivial α := hn
    obtain ⟨D, G, he⟩ := embed_levels lt hlt U V k
    exact locality_of_embedding lt hlt U V D G k he hpq hpq' hlen hr hp hq hp' hq' hctx

-- A matching window supplies all the shorter windows centered at its inner cuts.
private theorem rectangular_locality (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (U V : List α) (k a b a' b' : ℕ)
    (hab : a ≤ b) (hab' : a' ≤ b') (hlen : b - a = b' - a')
    (r l s : ℕ) (hr : ⌊8 * ell k⌋₊ ≤ r) (hlr : 2 * r ≤ l) (hsr : r ≤ s)
    (hla : l ≤ a) (hUb : b + s ≤ U.length)
    (hla' : l ≤ a') (hVb : b' + s ≤ V.length)
    (hctx : frag U (a - l) (b + s) = frag V (a' - l) (b' + s)) :
    (∀ x, a ≤ x → x ≤ b → (x ∈ boundaries lt U k ↔ a' + (x - a) ∈ boundaries lt V k)) ∧
    (∀ x y (A : StrSym α), a ≤ x → x ≤ y → y ≤ b → IsPhrase lt U k x y A →
        IsPhrase lt V k (a' + (x - a)) (a' + (y - a)) A) := by
  have htransfer (x y : ℕ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      let x' := a' + (x - a)
      let y' := a' + (y - a)
      (y ∈ boundaries lt U k ↔ y' ∈ boundaries lt V k) ∧
        ∀ A, IsPhrase lt U k x y A → IsPhrase lt V k x' y' A := by
    let x' := a' + (x - a)
    let y' := a' + (y - a)
    change (y ∈ boundaries lt U k ↔ y' ∈ boundaries lt V k) ∧
      ∀ A, IsPhrase lt U k x y A → IsPhrase lt V k x' y' A
    have hxy' : x' ≤ y' := by dsimp [x', y']; omega
    have hlen' : y - x = y' - x' := by dsimp [x', y']; omega
    have hyb' : y' ≤ b' := by dsimp [y']; omega
    have hx' : 2 * r ≤ x' := by dsimp [x']; omega
    have hsame : frag U (x - 2 * r) (y + r) = frag V (x' - 2 * r) (y' + r) := by
      have hu := frag_slice U (s := a - l) (a := x - 2 * r) (b := y + r)
        (t := b + s) (by omega) (by omega) (by omega)
      have hv := frag_slice V (s := a' - l) (a := x' - 2 * r) (b := y' + r)
        (t := b' + s) (by dsimp [x']; omega) (by omega) (by omega)
      rw [← hu, ← hv, hctx]
      congr 1 <;> dsimp [x', y'] <;> omega
    have fwd := locality_between lt hlt U V k hxy hxy' hlen' hr (by omega)
      (by omega) hx' (by omega) hsame
    have rev := locality_between lt hlt V U k hxy' hxy hlen'.symm hr hx'
      (by omega) (by omega) (by omega) hsame.symm
    exact ⟨⟨fwd.1, rev.1⟩, fwd.2⟩
  refine ⟨fun x hx hy => (htransfer x x hx le_rfl hy).1, ?_⟩
  exact fun x y A hx hxy hy => (htransfer x y hx hxy hy).2 A

theorem solution {α : Type} [DecidableEq α] (U V : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) (k a b a' b' : ℕ)
    (hab : a ≤ b) (hab' : a' ≤ b') (hlen : b - a = b' - a') :
    (∀ r : ℕ, ⌊8 * ell k⌋₊ ≤ r → 2 * r ≤ a → b + r ≤ U.length → 2 * r ≤ a' →
      b' + r ≤ V.length → frag U (a - 2 * r) (b + r) = frag V (a' - 2 * r) (b' + r) →
      (∀ x, a ≤ x → x ≤ b → (x ∈ boundaries lt U k ↔ a' + (x - a) ∈ boundaries lt V k)) ∧
      (∀ x y (A : StrSym α), a ≤ x → x ≤ y → y ≤ b → IsPhrase lt U k x y A →
        IsPhrase lt V k (a' + (x - a)) (a' + (y - a)) A)) ∧
    (muk k ≤ a → b + muk k ≤ U.length → muk k ≤ a' → b' + muk k ≤ V.length →
      frag U (a - muk k) (b + muk k) = frag V (a' - muk k) (b' + muk k) →
      (∀ x, a ≤ x → x ≤ b → (x ∈ boundaries lt U k ↔ a' + (x - a) ∈ boundaries lt V k)) ∧
      (∀ x y (A : StrSym α), a ≤ x → x ≤ y → y ≤ b → IsPhrase lt U k x y A →
        IsPhrase lt V k (a' + (x - a)) (a' + (y - a)) A)) := by
  constructor
  · intro r hr
    exact rectangular_locality lt hlt U V k a b a' b' hab hab' hlen r (2 * r) r hr le_rfl le_rfl
  · exact rectangular_locality lt hlt U V k a b a' b' hab hab' hlen
      ⌊8 * ell k⌋₊ (muk k) (muk k) le_rfl le_rfl (by unfold muk; omega)
