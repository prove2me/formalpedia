-- Prove2me | solution 1 for DynStrings.lemma_5_3_witness_fragments
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:50:25.502386+00:00
-- url     : https://prove2.me/submissions/bee5195f-8040-493e-8afb-60b94b3188d6

import Definitions.hex_b3.hex_15.Def_DynStrings_Novelty
import Theorems.hex_ec.hex_5a.Thm_DynStrings_fact_4_4_local_sparsity
import Theorems.hex_2a.hex_88.Thm_DynStrings_lemma_4_10_locality_across_strings

open DynStrings

variable {α : Type}

private theorem mem_unfolding [DecidableEq α] {w : List (StrSym α)} {A : StrSym α} :
    A ∈ StrSym.symsL w ↔ ∃ B ∈ w, A ∈ B.syms := by
  induction w with
  | nil => simp [StrSym.symsL]
  | cons B w ih => simp [StrSym.symsL, ih]

private theorem mem_own_unfolding [DecidableEq α] (A : StrSym α) : A ∈ A.syms := by
  cases A <;> simp [StrSym.syms]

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

private theorem block_no_interior_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    b ≤ w.length ∧ ∀ c, a < c → c < b → ¬ IsCut lt k w c := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := (congrArg Prod.snd heq)
  have hbLen : b ≤ w.length := (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1
  refine ⟨hbLen, ?_⟩
  intro c hac hcb hc
  have hcL : c ∈ L := mem_cuts.mpr ⟨by omega, hc⟩
  obtain ⟨i, hi, heqc⟩ := List.getElem_of_mem hcL
  have hsorted := List.pairwise_iff_getElem.mp (show L.Pairwise (· < ·) from cuts_increasing lt k w)
  rcases lt_trichotomy i j with hij | hij | hij
  · have hca : c < a := calc
      c = L[i] := heqc.symm
      _ < L[j] := hsorted i j hi hj' hij
      _ = a := ha
    exact (not_lt_of_ge hac.le) hca
  · subst i
    exact (lt_irrefl _) (ha.symm.trans heqc ▸ hac)
  · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with he | hlt
    · subst i
      exact (lt_irrefl _) (heqc.symm.trans hb ▸ hcb)
    · have hbc : b < c := calc
        b = L[j + 1] := hb.symm
        _ < L[i] := hsorted (j + 1) i hlen hi hlt
        _ = c := heqc
      exact (not_lt_of_ge hcb.le) hbc

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)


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

private theorem late_level_short (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    (X : List α) {k : ℕ} (hk : kappa X.length ≤ k) : (level lt X k).length ≤ 1 := by
  let b : ℝ := 4 / 3
  let n : ℝ := X.length
  let t := ⌈Real.logb b (4 * max 2 n)⌉₊
  have hc : 2 * t ≤ k := hk
  have hb : 1 < b := by norm_num [b]
  have hx : 0 < 4 * max 2 n := mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
  have hpow : 4 * max 2 n ≤ b ^ t := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow hb hx).1 (Nat.le_ceil _)
  have hexp : (t : ℤ) ≤ (((k + 1 + 1) / 2 : ℕ) : ℤ) - 1 := by omega
  have hell : b ^ t ≤ ell (k + 1) := by
    unfold ell
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hb.le hexp
  have h4n : 4 * n ≤ ell (k + 1) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (hpow.trans hell)
  have hpos : 0 < ell (k + 1) := hx.trans_le (hpow.trans hell)
  have hratio : 4 * n / ell (k + 1) ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using h4n)
  have hbound := (fact_4_4_local_sparsity X k lt hlt).2
  have hlt₂ : ((level lt X k).length : ℝ) < 2 :=
    hbound.trans_le (by linarith only [hratio])
  have hnat : (level lt X k).length < 2 := by exact_mod_cast hlt₂
  omega

private theorem frag_length {β : Type} (w : List β) {a b : ℕ} (hb : b ≤ w.length) :
    (frag w a b).length = b - a := by
  simp only [frag, List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb _)

private theorem frag_slice {β : Type} (w : List β) {s a b t : ℕ}
    (hs : s ≤ a) (hab : a ≤ b) (ht : b ≤ t) :
    frag (frag w s t) (a - s) (b - s) = frag w a b := by
  simp only [frag, List.drop_take, List.drop_drop, List.take_take]
  congr 2 <;> omega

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

private theorem val_runRound (k : ℕ) (w : List (StrSym α)) :
    StrSym.valL (runRound k w) = StrSym.valL w := by
  classical
  let G := w.splitBy (fun a b : StrSym α => decide (a = b))
  have h : StrSym.valL (runRound k w) = StrSym.valL G.flatten := by
    unfold runRound
    rw [List.flatMap_def, valL_flatten, List.map_map, valL_flatten]
    congr 1
    apply List.map_congr_left
    intro g hg
    cases g with
    | nil => rfl
    | cons A rest =>
      dsimp only [Function.comp_apply]
      split
      next _ =>
        have heq : A :: rest = List.replicate (A :: rest).length A :=
          List.eq_replicate_of_mem (fun B hB => group_eq_head hg hB)
        have hv := congrArg StrSym.valL heq
        rw [valL_replicate] at hv
        simpa [StrSym.valL, StrSym.val] using hv.symm
      next _ => rfl
  rw [h, List.flatten_splitBy]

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

-- The first j consecutive blocks fill exactly the interval up to cut j.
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

private def novelWords (X : List α) (𝒞 : Multiset (List α)) (r : ℕ) : Finset (List α) :=
  subs r X \ subsColl r 𝒞

private def FirstNovel (X : List α) (𝒞 : Multiset (List α)) (s r : ℕ) : Prop :=
  s + r ≤ X.length ∧ frag X s (s + r) ∈ novelWords X 𝒞 r ∧
    ∀ t < s, frag X t (t + r) ≠ frag X s (s + r)

private theorem mem_subs_iff {w S : List α} {r : ℕ} :
    w ∈ subs r S ↔ ∃ i, i + r ≤ S.length ∧ frag S i (i + r) = w := by
  simp only [subs, List.mem_toFinset, List.mem_map, List.mem_range]
  exact exists_congr (fun _ => and_congr_left' (by omega))

private theorem mem_subsColl_iff {w : List α} {𝒞 : Multiset (List α)} {r : ℕ} :
    w ∈ subsColl r 𝒞 ↔ ∃ Y ∈ 𝒞, ∃ i, i + r ≤ Y.length ∧ frag Y i (i + r) = w := by
  simp [subsColl, mem_subs_iff]

private theorem firstNovel_extend {X : List α} {𝒞 : Multiset (List α)} {a r s R : ℕ}
    (h : FirstNovel X 𝒞 a r) (hsa : s ≤ a) (hb : a + r ≤ s + R)
    (hs : s + R ≤ X.length) : FirstNovel X 𝒞 s R := by
  refine ⟨hs, Finset.mem_sdiff.mpr ⟨mem_subs_iff.mpr ⟨s, hs, rfl⟩, ?_⟩, ?_⟩
  · intro hc
    obtain ⟨Y, hY, t, ht, heq⟩ := mem_subsColl_iff.mp hc
    apply (Finset.mem_sdiff.mp h.2.1).2
    apply mem_subsColl_iff.mpr
    let a' := t + (a - s)
    have ha' : a' + r ≤ t + R := by dsimp [a']; omega
    have hleft : frag (frag Y t (t + R)) (a' - t) (a' + r - t) = frag Y a' (a' + r) :=
      frag_slice Y (by dsimp [a']; omega) (by omega) ha'
    have hright := frag_slice X hsa (show a ≤ a + r by omega) hb
    rw [heq, show a' - t = a - s by dsimp [a']; omega,
      show a' + r - t = a + r - s by dsimp [a']; omega, hright] at hleft
    exact ⟨Y, hY, a', ha'.trans ht, hleft.symm⟩
  · intro t ht heq
    let a' := t + (a - s)
    have ha' : a' + r ≤ t + R := by dsimp [a']; omega
    have hleft : frag (frag X t (t + R)) (a' - t) (a' + r - t) = frag X a' (a' + r) :=
      frag_slice X (by dsimp [a']; omega) (by omega) ha'
    rw [heq, show a' - t = a - s by dsimp [a']; omega,
      show a' + r - t = a + r - s by dsimp [a']; omega,
      frag_slice X hsa (show a ≤ a + r by omega) hb] at hleft
    exact h.2.2 a' (by dsimp [a']; omega) hleft.symm

-- A grid cell is marked when all of its starts yield first novel windows.
private noncomputable def goodCells (X : List α) (𝒞 : Multiset (List α))
    (R u : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X.length + 1)).filter (fun j =>
    ∀ i < u, FirstNovel X 𝒞 (j * u + i) R)

private noncomputable def textCover (X : List α) (𝒞 : Multiset (List α))
    (R u : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, R) (insert (X.length - R, X.length)
    ((goodCells X 𝒞 R u).image (fun j => (j * u, j * u + R))))

private theorem goodCells_card (X : List α) (𝒞 : Multiset (List α)) (R u : ℕ) (hu : 0 < u) :
    (goodCells X 𝒞 R u).card * u ≤ enov R X 𝒞 := by
  classical
  let t := (goodCells X 𝒞 R u) ×ˢ Finset.range u
  let start (p : ℕ × ℕ) := p.1 * u + p.2
  let W (p : ℕ × ℕ) := frag X (start p) (start p + R)
  have hg (p : ℕ × ℕ) (hp : p ∈ t) : p.2 < u ∧ FirstNovel X 𝒞 (start p) R := by
    obtain ⟨hj, hi⟩ := Finset.mem_product.mp hp
    exact ⟨Finset.mem_range.mp hi,
      (Finset.mem_filter.mp hj).2 _ (Finset.mem_range.mp hi)⟩
  have hinj : Set.InjOn W (t : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    obtain ⟨hp₂, hpn⟩ := hg p hp
    obtain ⟨hq₂, hqn⟩ := hg q hq
    have hstart : start p = start q := by
      rcases lt_trichotomy (start p) (start q) with h | h | h
      · exact (hqn.2.2 (start p) h heq).elim
      · exact h
      · exact (hpn.2.2 (start q) h heq.symm).elim
    have hmod (q : ℕ × ℕ) (hq : q.2 < u) : start q % u = q.2 := by
      dsimp [start]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    have he₂ : p.2 = q.2 := by
      have h := congrArg (fun n : ℕ => n % u) hstart
      simpa only [hmod p hp₂, hmod q hq₂] using h
    have he₁ : p.1 = q.1 := by
      apply Nat.mul_right_cancel hu
      dsimp [start] at hstart
      omega
    exact Prod.ext he₁ he₂
  have h := Finset.card_le_card_of_injOn (s := t) (t := novelWords X 𝒞 R)
    W (fun p hp => (hg p hp).2.2.1) hinj
  simpa [t, Finset.card_product, novelWords, enov] using h

private theorem textCover_card (X : List α) (𝒞 : Multiset (List α)) (R u : ℕ) (hu : 0 < u)
    (hR : R = 4 * u) :
    ((textCover X 𝒞 R u).card : ℝ) ≤ 4 * (1 + (enov R X 𝒞 : ℝ) / R) := by
  have h : (textCover X 𝒞 R u).card ≤ 2 + (goodCells X 𝒞 R u).card := by
    unfold textCover
    have hstep := Finset.card_insert_le (a := (0, R))
      (s := insert (X.length - R, X.length)
        ((goodCells X 𝒞 R u).image (fun j => (j * u, j * u + R))))
    have hstep' := Finset.card_insert_le (a := (X.length - R, X.length))
      (s := (goodCells X 𝒞 R u).image (fun j => (j * u, j * u + R)))
    have hi := Finset.card_image_le (s := goodCells X 𝒞 R u) (f := fun j => (j * u, j * u + R))
    omega
  have hc : ((goodCells X 𝒞 R u).card : ℝ) * (u : ℝ) ≤ enov R X 𝒞 := by
    exact_mod_cast goodCells_card X 𝒞 R u hu
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hRu : (R : ℝ) = 4 * (u : ℝ) := by exact_mod_cast hR
  have hb : ((goodCells X 𝒞 R u).card : ℝ) ≤ (enov R X 𝒞 : ℝ) / u :=
    (le_div_iff₀ huR).2 hc
  have hr : 4 * ((enov R X 𝒞 : ℝ) / R) = (enov R X 𝒞 : ℝ) / u := by
    rw [hRu]
    ring
  rw [mul_add, mul_one, hr]
  have h' : ((textCover X 𝒞 R u).card : ℝ) ≤ 2 + ((goodCells X 𝒞 R u).card : ℝ) := by
    exact_mod_cast h
  linarith only [h', hb]

private theorem textCover_valid {X : List α} {𝒞 : Multiset (List α)} {R u : ℕ}
    (hu : 0 < u) (hn : R ≤ X.length) {p : ℕ × ℕ} (hp : p ∈ textCover X 𝒞 R u) :
    p.1 ≤ p.2 ∧ p.2 ≤ X.length ∧ p.2 - p.1 ≤ R := by
  classical
  simp only [textCover, Finset.mem_insert, Finset.mem_image] at hp
  rcases hp with rfl | rfl | ⟨j, hj, rfl⟩
  · simp [hn]
  · simp; omega
  · have hj' := (Finset.mem_filter.mp hj).2 0 hu
    simp only [Nat.add_zero] at hj'
    exact ⟨by omega, hj'.1, by omega⟩

private theorem textCover_boundary {X : List α} {𝒞 : Multiset (List α)} {R u q : ℕ}
    (hq : q ≤ X.length) (h : q ≤ R ∨ X.length - R ≤ q) :
    ∃ p ∈ textCover X 𝒞 R u, p.1 ≤ q ∧ q ≤ p.2 := by
  rcases h with h | h
  · exact ⟨(0, R), by simp [textCover], Nat.zero_le _, h⟩
  · exact ⟨(X.length - R, X.length), by simp [textCover], h, hq⟩

private theorem textCover_interior {X : List α} {𝒞 : Multiset (List α)} {R u q a r : ℕ}
    (hu : 0 < u) (hR : R = 4 * u) (hq : R < q) (hn : q + R ≤ X.length)
    (haq : a ≤ q) (hqa : q ≤ a + r) (hr : r ≤ 2 * u) (h : FirstNovel X 𝒞 a r) :
    ∃ p ∈ textCover X 𝒞 R u, p.1 ≤ q ∧ q ≤ p.2 := by
  let lo := a + r - R
  let j := lo / u + 1
  have hdiv := Nat.mod_add_div lo u
  have hmod : lo % u < u := Nat.mod_lt lo hu
  have hstart : j * u = u * (lo / u) + u := by dsimp [j]; ring
  have hlo : a + r - R ≤ j * u := by omega
  have hup : j * u ≤ a + r - R + u := by omega
  have hja : ∀ i < u, j * u + i ≤ a := by
    intro i hi
    omega
  have hjn : j * u ≤ X.length := (hja 0 hu).trans (haq.trans (by omega))
  have hjN : j < X.length + 1 := by
    have hjle : j ≤ j * u := by
      simpa using Nat.mul_le_mul_left j (Nat.one_le_iff_ne_zero.mpr hu.ne')
    omega
  have hjg : j ∈ goodCells X 𝒞 R u := by
    classical
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, ?_⟩
    intro i hi
    exact firstNovel_extend h (hja i hi) (by omega) (by have := hja i hi; omega)
  refine ⟨(j * u, j * u + R), ?_, ?_, by omega⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjg, rfl⟩))
  · simpa using (hja 0 hu).trans haq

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

private theorem bnd_inj (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) (h : bnd lt X k i = bnd lt X k j) : i = j :=
  le_antisymm ((bnd_order lt X k hi hj).1 h.le) ((bnd_order lt X k hj hi).1 h.ge)

private theorem bnd_full (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : bnd lt X k (level lt X k).length = X.length := by
  simp [bnd, val_level]

private theorem bnd_le_text (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i : ℕ} (hi : i ≤ (level lt X k).length) : bnd lt X k i ≤ X.length :=
  (bnd_full lt X k) ▸ (bnd_order lt X k hi le_rfl).2 hi

private theorem bnd_difference (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    bnd lt X k j - bnd lt X k i = (StrSym.valL (frag (level lt X k) i j)).length := by
  unfold bnd
  conv_lhs =>
    rw [show j = i + (j - i) by omega, List.take_add, valL_append, List.length_append]
  simp [frag]

omit [DecidableEq α] in
private theorem valL_len_bound (w : List (StrSym α)) {v : ℝ}
    (h : ∀ A ∈ w, (A.len : ℝ) ≤ v) : ((StrSym.valL w).length : ℝ) ≤ (w.length : ℝ) * v := by
  induction w with
  | nil => simp [StrSym.valL]
  | cons A w ih =>
    simp only [StrSym.valL, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hA := h A (by simp)
    have hw := ih (fun B hB => h B (by simp [hB]))
    change (A.len : ℝ) + _ ≤ _
    linarith

private theorem bnd_active_length (lt : ℕ → StrSym α → StrSym α → Prop) (X : List α)
    (k m : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ (level lt X k).length)
    (hm : j - i ≤ m) (ha : ∀ A ∈ frag (level lt X k) i j, Active (k + 1) A) :
    ((bnd lt X k j - bnd lt X k i : ℕ) : ℝ) ≤ (m : ℝ) * ell (k + 1) := by
  rw [bnd_difference lt X k hij]
  exact (valL_len_bound _ ha).trans (by
    rw [frag_length _ hj]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by unfold ell; positivity))

private theorem even_level_step (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) {k : ℕ} (hk : Odd k) :
    level lt X (k + 1) = blockRound lt (k + 1) (level lt X k) := by
  rw [level, DynStrings.round, if_neg]
  have := Nat.odd_iff.mp hk
  omega

private theorem adjacent_block_data (lt : ℕ → StrSym α → StrSym α → Prop) (X : List α)
    {k : ℕ} (hk : Odd k) {j : ℕ}
    (hj : j < (blockIntervals lt (k + 1) (level lt X k)).length) :
    let w := level lt X k
    let p := (blockIntervals lt (k + 1) w)[j]
    (level lt X (k + 1))[j]? = some (blockRoot w p) ∧
      bnd lt X (k + 1) j = bnd lt X k p.1 ∧
      bnd lt X (k + 1) (j + 1) = bnd lt X k p.2 := by
  let w := level lt X k
  let L := cuts lt (k + 1) w
  let P := blockIntervals lt (k + 1) w
  change j < P.length at hj
  change (level lt X (k + 1))[j]? = some (blockRoot w P[j]) ∧
    bnd lt X (k + 1) j = bnd lt X k P[j].1 ∧ bnd lt X (k + 1) (j + 1) = bnd lt X k P[j].2
  have hj' : j + 1 < L.length := by
    have h := hj
    change j < (L.zip L.tail).length at h
    simp only [List.length_zip, List.length_tail] at h
    omega
  have hjz : j < (L.zip L.tail).length := hj
  have hz := List.getElem_zip (l := L) (l' := L.tail) (i := j) (h := hjz)
  rw [List.getElem_tail] at hz
  have heq : P[j] = (L[j]'(Nat.lt_of_succ_lt hj'), L[j + 1]) := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [even_level_step lt X hk, block_as_map, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some]
  · calc
      _ = bnd lt X k (L[j]'(Nat.lt_of_succ_lt hj')) := by
        unfold bnd
        rw [even_level_step lt X hk, block_prefix lt (k + 1) w (Nat.lt_of_succ_lt hj')]
      _ = _ := congrArg (bnd lt X k) (congrArg Prod.fst heq).symm
  · calc
      _ = bnd lt X k L[j + 1] := by
        unfold bnd
        rw [even_level_step lt X hk, block_prefix lt (k + 1) w hj']
      _ = _ := congrArg (bnd lt X k) (congrArg Prod.snd heq).symm

private theorem block_is_phrase (lt : ℕ → StrSym α → StrSym α → Prop) (X : List α)
    {k a b : ℕ} (hk : Odd k) (hab : (a, b) ∈ blockIntervals lt (k + 1) (level lt X k))
    (hlen : 2 ≤ b - a) :
    IsPhrase lt X (k + 1) (bnd lt X k a) (bnd lt X k b)
      (.tuple (frag (level lt X k) a b)) := by
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hab
  have h := adjacent_block_data lt X hk hj
  dsimp only at h
  simp only [heq, blockRoot, hlen, if_true] at h
  exact ⟨j, h.1, h.2.1, h.2.2⟩

private theorem phrase_is_block (lt : ℕ → StrSym α → StrSym α → Prop) (X : List α)
    {k a b : ℕ} {A : StrSym α} (hk : Odd k) (ha : a ≤ (level lt X k).length)
    (hb : b ≤ (level lt X k).length)
    (h : IsPhrase lt X (k + 1) (bnd lt X k a) (bnd lt X k b) A) :
    (a,b) ∈ blockIntervals lt (k + 1) (level lt X k) := by
  obtain ⟨j, hsome, ha', hb'⟩ := h
  have hj : j < (blockIntervals lt (k + 1) (level lt X k)).length := by
    have h := (List.getElem?_eq_some_iff.mp hsome).1
    simpa only [even_level_step lt X hk, block_as_map, List.length_map] using h
  let p := (blockIntervals lt (k + 1) (level lt X k))[j]
  have hp : p ∈ blockIntervals lt (k + 1) (level lt X k) := List.getElem_mem hj
  have ⟨hp₁, hp₂⟩ := block_valid (Prod.eta p ▸ hp)
  obtain ⟨_, e₁, e₂⟩ := adjacent_block_data lt X hk hj
  change bnd lt X (k + 1) j = bnd lt X k p.1 at e₁
  change bnd lt X (k + 1) (j + 1) = bnd lt X k p.2 at e₂
  have hpeq : p = (a, b) := Prod.ext
    (bnd_inj lt X k (by omega) ha (e₁.symm.trans ha'))
    (bnd_inj lt X k hp₂ hb (e₂.symm.trans hb'))
  exact hpeq ▸ hp

omit [DecidableEq α] in
private theorem active_in_block {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w)
    (hlen : 2 ≤ b - a) {A : StrSym α} (hA : A ∈ frag w a b) : Active k A := by
  obtain ⟨hb, hcuts⟩ := block_no_interior_cut h
  obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hA
  have hi' : i < b - a := by
    simp only [frag, List.length_take, List.length_drop] at hi
    omega
  have hj : a + i < w.length := by omega
  have hget : w[a + i]? = some A := by
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨hj, by simpa [frag] using hval⟩
  by_contra hp
  by_cases ha : i = 0
  · apply hcuts (a + 1) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨A, by simpa [ha] using hget, hp⟩⟩)
  · apply hcuts (a + i) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (Or.inl ⟨A, hget, hp⟩)⟩)


-- A transition from a cut at or below i to one above i supplies its block.
private theorem zip_tail_covers {i x : ℕ} (xs : List ℕ) (hx : x ≤ i)
    (h : ∃ b ∈ xs, i < b) :
    ∃ a b, (a, b) ∈ (x :: xs).zip xs ∧ a ≤ i ∧ i < b := by
  induction xs generalizing x with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : i < y
    · exact ⟨x, y, by simp, hx, hy⟩
    · have htail : ∃ b ∈ ys, i < b := by
        obtain ⟨b, hb, hi⟩ := h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hy hi).elim
        · exact ⟨b, hb, hi⟩
      obtain ⟨a, b, hab, ha, hi⟩ := ih (Nat.le_of_not_gt hy) htail
      exact ⟨a, b, by simp [hab], ha, hi⟩

omit [DecidableEq α] in
private theorem block_covers_index (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) {i : ℕ} (hi : i < w.length) :
    ∃ a b, (a, b) ∈ blockIntervals lt k w ∧ a ≤ i ∧ i < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  have hzero : 0 ∈ L := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ L := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted : L.Pairwise (· < ·) := cuts_increasing lt k w
  cases heq : L with
  | nil => simp [heq] at hzero
  | cons x xs =>
    have hx : x = 0 := by
      rw [heq] at hzero hsorted
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    have hend' : w.length ∈ xs := by
      rw [heq] at hend
      rcases List.mem_cons.mp hend with he | ht
      · omega
      · exact ht
    obtain ⟨a, b, hab, ha, hb⟩ :=
      zip_tail_covers xs (x := x) (i := i) (by omega) ⟨w.length, hend', hi⟩
    have hblock : (a, b) ∈ blockIntervals lt k w := by
      change (a, b) ∈ L.zip L.tail
      simpa [heq] using hab
    exact ⟨a, b, hblock, ha, hb, (block_no_interior_cut hblock).1⟩

omit [DecidableEq α] in
private theorem index_in_frag {w : List (StrSym α)} {a b i : ℕ}
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ w.length) : w[i]'(hi.trans_le hb) ∈ frag w a b := by
  have hlocal : i - a < (frag w a b).length := by
    simp only [frag, List.length_take, List.length_drop]
    omega
  have heq : a + (i - a) = i := by omega
  have hmem := List.getElem_mem (l := frag w a b) hlocal
  simpa only [frag, List.getElem_take, List.getElem_drop, heq] using hmem

-- Every input symbol keeps its unfolding and is either still a top-level
-- symbol or is consumed in an active group of length at least two.
private theorem round_tracks_input (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) {A : StrSym α} (hA : A ∈ w) :
    A.syms ⊆ StrSym.symsL (DynStrings.round lt k w) ∧
      (A ∈ DynStrings.round lt k w ∨ (w.length ≠ 1 ∧ Active k A)) := by
  classical
  have hstay {v : List (StrSym α)} (h : A ∈ v) :
      A.syms ⊆ StrSym.symsL v ∧ (A ∈ v ∨ (w.length ≠ 1 ∧ Active k A)) :=
    ⟨fun _ hZ => mem_unfolding.mpr ⟨A, h, hZ⟩, Or.inl h⟩
  unfold DynStrings.round
  split
  next _ =>
    have hflat : A ∈ (w.splitBy (fun a b : StrSym α => decide (a = b))).flatten := by
      rwa [List.flatten_splitBy]
    obtain ⟨g, hg, hAg⟩ := List.mem_flatten.mp hflat
    cases g with
    | nil => simp at hAg
    | cons B g =>
      by_cases hc : 2 ≤ (B :: g).length ∧ Active k B
      · have hAr : A = B := group_eq_head hg hAg
        have hr : StrSym.run B (B :: g).length ∈ runRound k w :=
          List.mem_flatMap.mpr ⟨B :: g, hg, by
            change _ ∈ (if 2 ≤ (B :: g).length ∧ Active k B then
              [StrSym.run B (B :: g).length] else B :: g)
            rw [if_pos hc]
            simp⟩
        have hlen := (group_sublist hg).length_le
        refine ⟨?_, Or.inr ⟨by omega, hAr ▸ hc.2⟩⟩
        intro Z hZ
        exact mem_unfolding.mpr ⟨_, hr, by
          rw [StrSym.syms, Finset.mem_insert]
          exact Or.inr (hAr ▸ hZ)⟩
      · apply hstay
        refine List.mem_flatMap.mpr ⟨B :: g, hg, ?_⟩
        change _ ∈ (if 2 ≤ (B :: g).length ∧ Active k B then
          [StrSym.run B (B :: g).length] else B :: g)
        rwa [if_neg hc]
  next _ =>
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hA
    obtain ⟨a, b, hab, ha, hib, hb⟩ := block_covers_index lt k w hi
    have hAf : A ∈ frag w a b := heq ▸ index_in_frag ha hib hb
    by_cases hlen : 2 ≤ b - a
    · have htuple : StrSym.tuple (frag w a b) ∈ blockRound lt k w :=
        List.mem_flatMap.mpr ⟨(a, b), hab, by simp [hlen]⟩
      refine ⟨?_, Or.inr ⟨by omega, active_in_block hab hlen hAf⟩⟩
      intro Z hZ
      exact mem_unfolding.mpr ⟨_, htuple, by
        rw [StrSym.syms, Finset.mem_insert]
        exact Or.inr (mem_unfolding.mpr ⟨A, hAf, hZ⟩)⟩
    · exact hstay (List.mem_flatMap.mpr ⟨(a, b), hab, by simpa [hlen] using hAf⟩)

private theorem unfolding_monotone (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) : Monotone (fun k => StrSym.symsL (level lt X k)) := by
  apply monotone_nat_of_le_succ
  intro k A hA
  obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
  exact (round_tracks_input lt (k + 1) (level lt X k) hB).1 hAB


private theorem interior_phrase_in_grammar (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (Y : List α) {k p q : ℕ} {A : StrSym α} (hp : 0 < p)
    (h : IsPhrase lt Y k p q A) : A ∈ grammar lt Y := by
  obtain ⟨j, hsome, heq, _⟩ := h
  have hj := (List.getElem?_eq_some_iff.mp hsome).1
  have hjpos : 0 < j := by
    by_contra! hh
    have e : j = 0 := by omega
    rw [e] at heq
    simp [bnd, StrSym.valL] at heq
    omega
  have hk : k ≤ kappa Y.length := by
    by_contra! hn
    have hshort := late_level_short lt hlt Y hn.le
    omega
  have hA : A ∈ level lt Y k := List.mem_of_getElem? hsome
  exact unfolding_monotone lt Y hk (mem_unfolding.mpr ⟨A, hA, mem_own_unfolding A⟩)

private theorem transfer_level_fragment (lt : ℕ → StrSym α → StrSym α → Prop)
    (X Y : List α) (k : ℕ) {a b : ℕ} (hab : a < b) (hb : b ≤ (level lt X k).length)
    (shift : ℕ → ℕ)
    (htransfer : ∀ i, a ≤ i → i < b → ∀ A : StrSym α,
      IsPhrase lt X k (bnd lt X k i) (bnd lt X k (i + 1)) A →
      IsPhrase lt Y k (shift (bnd lt X k i)) (shift (bnd lt X k (i + 1))) A) :
    ∃ j, j + (b - a) ≤ (level lt Y k).length ∧
      bnd lt Y k j = shift (bnd lt X k a) ∧
      bnd lt Y k (j + (b - a)) = shift (bnd lt X k b) ∧
      frag (level lt Y k) j (j + (b - a)) = frag (level lt X k) a b := by
  let u := level lt X k
  let v := level lt Y k
  let n := b - a
  have hmatch (i : ℕ) (hi : i < n) :
      ∃ j < v.length, v[j]? = u[a + i]? ∧ bnd lt Y k j = shift (bnd lt X k (a + i)) ∧
      bnd lt Y k (j + 1) = shift (bnd lt X k (a + i + 1)) := by
    have hui : a + i < u.length := by dsimp [u, n] at *; omega
    obtain ⟨j, hj, hp, hq⟩ := htransfer (a + i) (by omega) (by dsimp [n] at hi; omega) u[a + i]
      ⟨a + i, List.getElem?_eq_getElem hui, rfl, rfl⟩
    exact ⟨j, (List.getElem?_eq_some_iff.mp hj).1, hj.trans (List.getElem?_eq_getElem hui).symm, hp, hq⟩
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨j, hj, _, hstart, _⟩ := hmatch 0 hn
  simp only [Nat.add_zero] at hstart
  have hscan (i : ℕ) (hi : i ≤ n) :
      j + i ≤ v.length ∧ bnd lt Y k (j + i) = shift (bnd lt X k (a + i)) ∧
      (∀ t < i, v[j + t]? = u[a + t]?) := by
    induction i with
    | zero => simpa using And.intro hj.le hstart
    | succ i ih =>
      obtain ⟨hji, hjcut, hprev⟩ := ih (by omega)
      obtain ⟨j', hj', hval, hjcut', hnext⟩ := hmatch i (by omega)
      have he : j' = j + i := bnd_inj lt Y k hj'.le hji (hjcut'.trans hjcut.symm)
      subst j'
      refine ⟨by omega, by simpa [Nat.add_assoc] using hnext, ?_⟩
      intro t ht
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | h
      · exact hval
      · exact hprev t h
  obtain ⟨hjn, hcut, hword⟩ := hscan n le_rfl
  have haN : a + n = b := by dsimp [n]; omega
  refine ⟨j, hjn, hstart, by simpa only [haN] using hcut, ?_⟩
  have hvfrag : (frag v j (j + n)).length = n := by rw [frag_length v hjn]; omega
  have hufrag : (frag u a b).length = n := frag_length u hb
  apply List.ext_getElem (hvfrag.trans hufrag.symm)
  intro i hi hi'
  have hin : i < n := hvfrag ▸ hi
  have hv : j + i < v.length := by omega
  have hu : a + i < u.length := by dsimp [u, n] at *; omega
  have h := hword i hin
  rw [List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hu, Option.some.injEq] at h
  simpa only [frag, List.getElem_take, List.getElem_drop] using h

omit [DecidableEq α] in
private theorem frag_infix {β : Type} (w : List β) (a b : ℕ) : frag w a b <:+: w := by
  refine ⟨w.take a, (w.drop a).drop (b - a), ?_⟩
  simp [frag, List.append_assoc]

private theorem ell_step_le (k : ℕ) : ell k ≤ ell (k + 1) := by
  unfold ell
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem ell_next_one_le (k : ℕ) : 1 ≤ ell (k + 1) := by
  have hr : ell 1 = 1 := by norm_num [ell]
  have h := zpow_le_zpow_right₀ (a := (4 / 3 : ℝ))
    (m := (((1 + 1) / 2 : ℕ) : ℤ) - 1)
    (n := ((((k + 1 + 1) / 2 : ℕ) : ℤ) - 1)) (by norm_num) (by omega)
  exact hr ▸ h

private theorem witness_scale (k m : ℕ) (hm : 1 ≤ m) :
    ∃ u : ℕ, 0 < u ∧ Rscale k m = 4 * u ∧
      50 * (m : ℝ) * ell (k + 1) ≤ (Rscale k m : ℝ) ∧
      (Rscale k m : ℝ) ≤ 100 * (m : ℝ) * ell (k + 1) := by
  let x := 50 * (m : ℝ) * ell (k + 1)
  let e := ⌈Real.logb 2 x⌉₊
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : 50 ≤ x := by
    dsimp [x]
    have h := mul_le_mul hmr (ell_next_one_le k) (by norm_num) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    nlinarith only [h]
  have hxpos : 0 < x := by linarith
  have he : 2 ≤ e := by
    apply Nat.lt_ceil.mpr
    norm_num
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) hxpos).2 (by norm_num; linarith)
  let u := 2 ^ (e - 2)
  have hur : Rscale k m = 4 * u := by
    change 2 ^ e = 4 * 2 ^ (e - 2)
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (e - 2) = e by omega]
  refine ⟨u, by dsimp [u]; positivity, hur, ?_, ?_⟩
  · change x ≤ ((2 ^ e : ℕ) : ℝ)
    push_cast
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hxpos).1 (Nat.le_ceil _)
  · change ((2 ^ e : ℕ) : ℝ) ≤ 100 * (m : ℝ) * ell (k + 1)
    push_cast
    rw [← Real.rpow_natCast]
    have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show 1 ≤ x by linarith))
    calc
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.le
      _ = 100 * (m : ℝ) * ell (k + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hxpos,
          Real.rpow_one]
        dsimp [x]
        ring

private theorem novel_witness_context (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (X : List α) (𝒞 : Multiset (List α)) (k m : ℕ)
    (hm : 1 ≤ m) {i j u : ℕ} (hR : Rscale k m = 4 * u)
    (hscale : 50 * (m : ℝ) * ell (k + 1) ≤ (Rscale k m : ℝ))
    (hnear : Rscale k m < bnd lt X k j)
    (hfar : bnd lt X k j + Rscale k m ≤ X.length)
    (hW : IsWordWitness lt X 𝒞 k m i j ∨ IsTupleWitness lt X 𝒞 k m i j) :
    ∃ s r, s ≤ bnd lt X k j ∧ bnd lt X k j ≤ s + r ∧ r ≤ 2 * u ∧ FirstNovel X 𝒞 s r := by
  let w := level lt X k
  obtain ⟨hij, hj, hwidth, hactive⟩ :
      i < j ∧ j ≤ w.length ∧ j - i ≤ m ∧
        (∀ A ∈ frag w i j, Active (k + 1) A) := by
    rcases hW with hw | ht
    · exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
    · obtain ⟨_, hb, hlen, hlenm, _, _⟩ := ht
      have hb' := block_valid hb
      exact ⟨hb'.1, hb'.2, hlenm, fun A hA => active_in_block hb hlen hA⟩
  let p := bnd lt X k i
  let q := bnd lt X k j
  let ρ := ⌊8 * ell (k + 1)⌋₊
  have hpq : p ≤ q := (bnd_strict lt X k hij hj).le
  have hρ : 1 ≤ ρ := Nat.le_floor (by
    push_cast
    linarith [ell_next_one_le k])
  have hρr : (ρ : ℝ) ≤ 8 * ell (k + 1) := Nat.floor_le (by
    have := ell_next_one_le k
    linarith)
  have hρk : ⌊8 * ell k⌋₊ ≤ ρ := Nat.floor_mono
    (mul_le_mul_of_nonneg_left (ell_step_le k) (by norm_num))
  have hctx : (q - p) + 3 * ρ ≤ 2 * u := by
    have hlen := bnd_active_length lt X k m hij.le hj hwidth hactive
    change ((q - p : ℕ) : ℝ) ≤ _ at hlen
    have hu' : (Rscale k m : ℝ) = 4 * (u : ℝ) := by exact_mod_cast hR
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hs := mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ ell (k + 1) by
      linarith [ell_next_one_le k])
    have hc : ((q - p : ℕ) : ℝ) + 3 * (ρ : ℝ) ≤ 2 * (u : ℝ) := by
      nlinarith only [hlen, hρr, hu', hscale, hs]
    exact_mod_cast hc
  have hpρ : 2 * ρ ≤ p := by
    change Rscale k m < q at hnear
    omega
  have hqρ : q + ρ ≤ X.length := by
    change q + Rscale k m ≤ X.length at hfar
    omega
  let s := p - 2 * ρ
  let r := q + ρ - s
  have hs : s + r = q + ρ := by dsimp [s, r]; omega
  have hr : r ≤ 2 * u := by dsimp [s, r]; omega
  have hri : s + 2 * ρ = p := by dsimp [s]; omega
  have hwrep (Y : List α) (t : ℕ) (ht : t + r ≤ Y.length)
      (heq : frag Y t (t + r) = frag X s (s + r)) :
      ∃ i', i' + (j - i) ≤ (level lt Y k).length ∧
        bnd lt Y k i' = t + 2 * ρ ∧
        bnd lt Y k (i' + (j - i)) = t + 2 * ρ + (q - p) ∧
        frag (level lt Y k) i' (i' + (j - i)) = frag w i j ∧
        (IsTupleWitness lt X 𝒞 k m i j →
          IsPhrase lt Y (k + 1) (t + 2 * ρ) (t + 2 * ρ + (q - p))
            (.tuple (frag w i j))) := by
    let p' := t + 2 * ρ
    let q' := p' + (q - p)
    have hpq' : p' ≤ q' := Nat.le_add_right _ _
    have hsize : q - p = q' - p' := by dsimp [q']; omega
    have hp' : 2 * ρ ≤ p' := by dsimp [p']; omega
    have hq' : q' + ρ ≤ Y.length := by dsimp [s, r, p', q'] at *; omega
    have hctx' : frag X (p - 2 * ρ) (q + ρ) = frag Y (p' - 2 * ρ) (q' + ρ) := by
      rw [show p' - 2 * ρ = t by dsimp [p']; omega, show q' + ρ = t + r by
        dsimp [q', p', r, s]; omega, heq]
      rw [hs]
    have hlocal (l : ℕ) (hl : ⌊8 * ell l⌋₊ ≤ ρ) :=
      (lemma_4_10_locality_across_strings X Y lt hlt l p q p' q' hpq hpq' hsize).1
        ρ hl hpρ hqρ hp' hq' hctx'
    obtain ⟨i', hi', hpY, hqY, he⟩ :=
      transfer_level_fragment lt X Y k hij hj (fun x => p' + (x - p)) (by
        intro a hai haj A hA
        have hal : a ≤ w.length := by omega
        have han : a + 1 ≤ w.length := by omega
        exact (hlocal k hρk).2 _ _ _
          ((bnd_order lt X k (hij.le.trans hj) hal).2 hai)
          ((bnd_order lt X k hal han).2 (by omega))
          ((bnd_order lt X k han hj).2 (by omega)) hA)
    refine ⟨i', hi', ?_, hqY, he, ?_⟩
    · simpa only [p, Nat.sub_self, Nat.add_zero, p'] using hpY
    · intro htuple
      have ho := htuple.1
      have hph := block_is_phrase lt X ho htuple.2.1 htuple.2.2.1
      have htup := (hlocal (k + 1) le_rfl).2 p q _ le_rfl hpq le_rfl hph
      simpa [q', p'] using htup
  refine ⟨s, r, by dsimp [s]; omega, by omega, hr, ?_⟩
  refine ⟨hs ▸ hqρ, Finset.mem_sdiff.mpr ⟨mem_subs_iff.mpr ⟨s, hs ▸ hqρ, rfl⟩, ?_⟩, ?_⟩
  · intro hc
    obtain ⟨Y, hY, t, ht, heq⟩ := mem_subsColl_iff.mp hc
    obtain ⟨i', hi', hpY, hqY, he, htup⟩ := hwrep Y t ht heq
    rcases hW with hword | htuple
    · have hi'pos : 0 < i' := by
        by_contra! hn
        have heq : i' = 0 := by omega
        rw [heq] at hpY
        simp [bnd, StrSym.valL] at hpY
        omega
      have hns : (level lt Y k).length ≠ 1 := by omega
      apply hword.2.2.2.2.1 Y hY hns
      rw [← he]
      exact frag_infix _ _ _
    · apply htuple.2.2.2.2.1.2 Y hY
      exact interior_phrase_in_grammar lt hlt Y (by omega) (htup htuple)
  · intro t ht heq
    have htbound : t + r ≤ X.length := by omega
    obtain ⟨i', hi', hpX, hqX, he, htup⟩ := hwrep X t htbound heq
    have hii : i' < i := by
      by_contra! hn
      have hle := (bnd_order lt X k (by omega) (by omega)).2 hn
      change p ≤ bnd lt X k i' at hle
      omega
    rcases hW with hword | htuple
    · exact hword.2.2.2.2.2 i' hii he
    · have hblock := phrase_is_block lt X (a := i') (b := i' + (j - i)) htuple.1 (by omega) hi' (by
        rw [hpX, hqX]
        exact htup htuple)
      exact htuple.2.2.2.2.2 (i', i' + (j - i)) hblock hii he

private def cutHits (w : List (StrSym α)) (p : ℕ × ℕ) : Finset ℕ :=
    (Finset.range (w.length + 1)).filter (fun j =>
      p.1 ≤ (StrSym.valL (w.take j)).length ∧ (StrSym.valL (w.take j)).length ≤ p.2)

private def liftInterval (w : List (StrSym α)) (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if h : (cutHits w p).Nonempty then
    ((cutHits w p).min' h - m, (cutHits w p).max' h)
  else (0, 0)

omit [DecidableEq α] in
private theorem hit_lift_covers (w : List (StrSym α)) (m : ℕ) (p : ℕ × ℕ)
    {i j : ℕ} (hij : i ≤ j) (hm : j - i ≤ m) (hj : j ∈ cutHits w p) :
    (liftInterval w m p).1 ≤ i ∧ j ≤ (liftInterval w m p).2 := by
  have h : (cutHits w p).Nonempty := ⟨j, hj⟩
  rw [liftInterval, dif_pos h]
  have hlo := Finset.min'_le (cutHits w p) j hj
  exact ⟨by dsimp; omega, Finset.le_max' _ _ hj⟩

private theorem liftInterval_bound (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (X : List α) (k m : ℕ) (hm : 1 ≤ m)
    (p : ℕ × ℕ) (hp : p.1 ≤ p.2) (hp₂ : p.2 ≤ X.length)
    (hspan : p.2 - p.1 ≤ Rscale k m)
    (hscale : (Rscale k m : ℝ) ≤ 100 * (m : ℝ) * ell (k + 1)) :
    let o := liftInterval (level lt X k) m p
    o.1 ≤ o.2 ∧ o.2 ≤ (level lt X k).length ∧ ((o.2 - o.1 : ℕ) : ℝ) ≤ 500 * m := by
  let w := level lt X k
  let H := cutHits w p
  show (liftInterval w m p).1 ≤ (liftInterval w m p).2 ∧
    (liftInterval w m p).2 ≤ w.length ∧
    (((liftInterval w m p).2 - (liftInterval w m p).1 : ℕ) : ℝ) ≤ 500 * m
  unfold liftInterval
  split
  next h =>
    let i := H.min' h
    let j := H.max' h
    have hi : i ∈ H := Finset.min'_mem H h
    have hj : j ∈ H := Finset.max'_mem H h
    have hij : i ≤ j := Finset.min'_le H j hj
    have hinside (a : ℕ) (ha : a ∈ H) :
        a ≤ w.length ∧ p.1 ≤ bnd lt X k a ∧ bnd lt X k a ≤ p.2 := by
      simpa [H, cutHits, bnd, w, Nat.lt_succ_iff] using ha
    obtain ⟨hi₀, hip, _⟩ := hinside i hi
    obtain ⟨hj₀, _, hjp⟩ := hinside j hj
    have hcount : (Finset.Icc i j).card ≤ (boundaries lt X k ∩ Finset.Icc p.1 p.2).card := by
      apply Finset.card_le_card_of_injOn (bnd lt X k)
      · intro a ha
        obtain ⟨hia, haj⟩ := Finset.mem_Icc.mp ha
        have ha₀ : a ≤ w.length := haj.trans hj₀
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by
          dsimp [w] at ha₀
          omega), rfl⟩, Finset.mem_Icc.mpr
            ⟨hip.trans ((bnd_order lt X k hi₀ ha₀).2 hia),
              ((bnd_order lt X k ha₀ hj₀).2 haj).trans hjp⟩⟩
      · intro a ha b hb he
        exact bnd_inj lt X k ((Finset.mem_Icc.mp ha).2.trans hj₀)
          ((Finset.mem_Icc.mp hb).2.trans hj₀) he
    have hcard_Icc : (Finset.Icc i j).card = j + 1 - i := Nat.card_Icc _ _
    have hdiff : j - i ≤ (boundaries lt X k ∩ Finset.Icc p.1 p.2).card := by omega
    have hdiffR : ((j - i : ℕ) : ℝ) ≤ ((boundaries lt X k ∩ Finset.Icc p.1 p.2).card : ℝ) := by
      exact_mod_cast hdiff
    have hell : 0 < ell (k + 1) := by linarith [ell_next_one_le k]
    have hspanR : ((p.2 - p.1 : ℕ) : ℝ) ≤ 100 * (m : ℝ) * ell (k + 1) :=
      (by exact_mod_cast hspan : ((p.2 - p.1 : ℕ) : ℝ) ≤ (Rscale k m : ℝ)).trans hscale
    have hratio : (4 * (((p.2 - p.1 + 1 : ℕ) : ℝ)) - 4) / ell (k + 1) ≤ 400 * (m : ℝ) := by
      apply (div_le_iff₀ hell).2
      push_cast
      linarith only [hspanR]
    have hsparse := (fact_4_4_local_sparsity X k lt hlt).1 _ _ hp hp₂
    have hpair : (((j - (i - m) : ℕ) : ℝ)) ≤ ((j - i : ℕ) : ℝ) + (m : ℝ) := by
      exact_mod_cast (show j - (i - m) ≤ j - i + m by omega)
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    change i - m ≤ j ∧ j ≤ w.length ∧ _
    exact ⟨by omega, hj₀, by linarith only [hpair, hdiffR, hratio, hsparse, hmR]⟩
  next _ => simp

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α : Type) [DecidableEq α] (X : List α) (𝒞 : Multiset (List α))
      (k m : ℕ), 1 ≤ m →
      ∃ Φ : List (StrSym α) → Finset (ℕ × ℕ), ∀ lt : ℕ → StrSym α → StrSym α → Prop,
        IsOrderFamily lt →
        ((Φ (level lt X k)).card : ℝ) ≤ C₀ * DeltaLoc X 𝒞 k m ∧
        (∀ p ∈ Φ (level lt X k), p.1 ≤ p.2 ∧ p.2 ≤ (level lt X k).length ∧
          ((p.2 - p.1 : ℕ) : ℝ) ≤ C₀ * m) ∧
        (∀ i j, IsWordWitness lt X 𝒞 k m i j → ∃ p ∈ Φ (level lt X k), p.1 ≤ i ∧ j ≤ p.2) ∧
        (Odd k → ∀ a b, IsTupleWitness lt X 𝒞 k m a b →
          ∃ p ∈ Φ (level lt X k), p.1 ≤ a ∧ b ≤ p.2) := by
  classical
  refine ⟨500, by norm_num, ?_⟩
  intro α _ X 𝒞 k m hm
  obtain ⟨u, hu, hR, hlow, hhigh⟩ := witness_scale k m hm
  have hDelta : 1 ≤ DeltaLoc X 𝒞 k m := by
    unfold DeltaLoc
    exact le_add_of_nonneg_right (by positivity)
  by_cases hlong : X.length < Rscale k m
  · refine ⟨fun w => {(0, w.length)}, ?_⟩
    intro lt hlt
    have hell : 0 < ell (k + 1) := by linarith [ell_next_one_le k]
    have hn : (X.length : ℝ) ≤ 100 * (m : ℝ) * ell (k + 1) :=
      (by exact_mod_cast hlong.le : (X.length : ℝ) ≤ (Rscale k m : ℝ)).trans hhigh
    have hratio : 4 * (X.length : ℝ) / ell (k + 1) ≤ 400 * (m : ℝ) := by
      apply (div_le_iff₀ hell).2
      linarith only [hn]
    have hsparse := (fact_4_4_local_sparsity X k lt hlt).2
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      linarith only [hDelta]
    · intro p hp
      rcases Finset.mem_singleton.mp hp with rfl
      simp only [Nat.zero_le, le_refl, Nat.sub_zero, true_and]
      linarith only [hratio, hsparse, hmR]
    · intro i j hw
      exact ⟨(0, (level lt X k).length), Finset.mem_singleton_self _, Nat.zero_le _, hw.2.1⟩
    · intro hk a b ht
      exact ⟨(0, (level lt X k).length), Finset.mem_singleton_self _, Nat.zero_le _,
        (block_valid ht.2.1).2⟩
  · have hn : Rscale k m ≤ X.length := le_of_not_gt hlong
    let T := textCover X 𝒞 (Rscale k m) u
    refine ⟨fun w => T.image (liftInterval w m), ?_⟩
    intro lt hlt
    let w := level lt X k
    have hcover {i j : ℕ} (hW : IsWordWitness lt X 𝒞 k m i j ∨ IsTupleWitness lt X 𝒞 k m i j) :
        ∃ p ∈ T.image (liftInterval w m), p.1 ≤ i ∧ j ≤ p.2 := by
      obtain ⟨hij, hj, hwidth⟩ : i ≤ j ∧ j ≤ w.length ∧ j - i ≤ m := by
        rcases hW with hw | ht
        · exact ⟨hw.1.le, hw.2.1, hw.2.2.1⟩
        · have hb := block_valid ht.2.1
          exact ⟨hb.1.le, hb.2, ht.2.2.2.1⟩
      let q := bnd lt X k j
      have hq : q ≤ X.length := bnd_le_text lt X k hj
      obtain ⟨p, hp, hpa, hpb⟩ : ∃ p ∈ T, p.1 ≤ q ∧ q ≤ p.2 := by
        by_cases he : q ≤ Rscale k m ∨ X.length - Rscale k m ≤ q
        · exact textCover_boundary hq he
        · push Not at he
          have hfar : q + Rscale k m ≤ X.length := by omega
          obtain ⟨s, r, hs, hq', hr, hnov⟩ :=
            novel_witness_context lt hlt X 𝒞 k m hm hR hlow he.1 hfar hW
          exact textCover_interior hu hR he.1 hfar hs hq' hr hnov
      have hhit : j ∈ cutHits w p := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpa, hpb⟩
      exact ⟨liftInterval w m p, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
        (hit_lift_covers w m p hij hwidth hhit).1,
        (hit_lift_covers w m p hij hwidth hhit).2⟩
    refine ⟨?_, ?_, fun _ _ hw => hcover (Or.inl hw), fun _ _ _ ht => hcover (Or.inr ht)⟩
    · have hcard : ((T.image (liftInterval w m)).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have htext := textCover_card X 𝒞 (Rscale k m) u hu hR
      change ((T.image (liftInterval w m)).card : ℝ) ≤ _
      change (T.card : ℝ) ≤ 4 * DeltaLoc X 𝒞 k m at htext
      linarith only [hcard, htext, hDelta]
    · intro o ho
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨h₁, h₂, h₃⟩ := textCover_valid hu hn hp
      exact liftInterval_bound lt hlt X k m hm p h₁ h₂ h₃ hhigh
