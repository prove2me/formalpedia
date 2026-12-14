-- Prove2me | solution 1 for FMMM.TSM.tsm_assigned_iff
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:43.034255+00:00
-- url     : https://prove2.me/submissions/390a0655-b0ec-45ac-8279-afffb62f0a55

import Mathlib
import Definitions.hex_72.hex_eb.Def_FMMM_TSM_IsMaxTwoMatching
import Definitions.hex_6a.hex_e1.Def_FMMM_TSM_IsTSMColoring
import Definitions.hex_fc.hex_8c.Def_FMMM_TSM_tsmRun

open FMMM.TSM

section Pieces

variable {A J : Type} {p : List (A ⊕ J)} {a b : A} {j : J} {i k : ℕ}

private theorem endpoints (h : pieceEdge p i = some (a, j)) :
    (p[i]? = some (.inl a) ∧ p[i + 1]? = some (.inr j)) ∨
    (p[i]? = some (.inr j) ∧ p[i + 1]? = some (.inl a)) := by
  unfold pieceEdge at h
  split at h
  · cases h
    exact Or.inl ⟨by assumption, by assumption⟩
  · cases h
    exact Or.inr ⟨by assumption, by assumption⟩
  · contradiction

private theorem impPosition (h : pieceEdge p i = some (a, j)) :
    i + 1 < p.length ∧ ∃ s, i ≤ s ∧ s ≤ i + 1 ∧ p[s]? = some (.inr j) := by
  rcases endpoints h with ⟨_, hr⟩ | ⟨hl, hr⟩
  · exact ⟨(List.getElem?_eq_some_iff.mp hr).choose, i + 1, by omega, le_rfl, hr⟩
  · exact ⟨(List.getElem?_eq_some_iff.mp hr).choose, i, le_rfl, by omega, hl⟩

private def side : Option (A ⊕ J) → ℕ
  | some (.inr _) => 0
  | _ => 1

-- Moving one vertex along a piece changes sides and hence changes parity.
private theorem sideParity (adj : ∀ r : ℕ, r + 1 < p.length → ∃ e, pieceEdge p r = some e)
    (s : ℕ) (hs : s < p.length) :
    (s + side p[s]?) % 2 = side p.head? % 2 := by
  induction s with
  | zero => simp [List.head?_eq_getElem?]
  | succ s ih =>
    specialize ih (by omega)
    obtain ⟨⟨x, y⟩, he⟩ := adj s hs
    rcases endpoints he with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      rw [hl] at ih <;> rw [hr] <;> simp only [side] at ih ⊢ <;> omega

private theorem posInj {α : Type} {l : List α} {v : α} (hn : l.Nodup)
    (h : l[i]? = some v) (h' : l[k]? = some v) : i = k := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hk, he'⟩ := List.getElem?_eq_some_iff.mp h'
  exact hn.getElem_inj_iff.mp (he.trans he'.symm)

-- In a cycle the only repeated positions are the two copies of the starting vertex.
private theorem posEqOrEnds {α : Type} {l : List α} {v : α}
    (shape : l.Nodup ∨ (5 ≤ l.length ∧ l.head? = l.getLast? ∧ l.dropLast.Nodup))
    (h : l[i]? = some v) (h' : l[k]? = some v) :
    i = k ∨ (i = 0 ∧ k = l.length - 1) ∨ (k = 0 ∧ i = l.length - 1) := by
  rcases shape with hn | ⟨hlen, hloop, hn⟩
  · exact Or.inl (posInj hn h h')
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?] at hloop
  let f (r : ℕ) := if r = l.length - 1 then 0 else r
  have hf (r : ℕ) (hr : l[r]? = some v) : l.dropLast[f r]? = some v := by
    have hb := (List.getElem?_eq_some_iff.mp hr).choose
    rw [List.getElem?_dropLast]
    by_cases he : r = l.length - 1
    · rw [show f r = 0 from if_pos he, if_pos (by omega), hloop, ← he, hr]
    · rw [show f r = r from if_neg he, if_pos (by omega), hr]
  have he := posInj hn (hf i h) (hf k h')
  unfold f at he
  split_ifs at he <;> omega

private def exceptional (p : List (A ⊕ J)) : Prop :=
  p.Nodup ∧ Even (p.length - 1) ∧ ∃ j : J, p.head? = some (.inr j)

private def blueIndex (p : List (A ⊕ J)) (i : ℕ) : Prop :=
  (exceptional p ∧ (i ≤ 1 ∨ Odd i)) ∨ (¬exceptional p ∧ Even i)

private theorem sameIndex
    (adj : ∀ r : ℕ, r + 1 < p.length → ∃ e, pieceEdge p r = some e)
    (shape : p.Nodup ∨ (5 ≤ p.length ∧ p.head? = p.getLast? ∧ p.dropLast.Nodup))
    (hi : pieceEdge p i = some (a, j)) (hk : pieceEdge p k = some (b, j))
    (hc : blueIndex p i ↔ blueIndex p k) : i = k := by
  obtain ⟨hi', s, hsi, his, hs⟩ := impPosition hi
  obtain ⟨hk', t, htk, hkt, ht⟩ := impPosition hk
  have ps := sideParity adj s (by omega)
  have pt := sideParity adj t (by omega)
  rw [hs] at ps
  rw [ht] at pt
  simp only [side, Nat.add_zero] at ps pt
  by_cases he : exceptional p
  · simp only [blueIndex, he, Nat.odd_iff, true_and, not_true, false_and, or_false] at hc
    obtain ⟨hn, _, y, hy⟩ := he
    have hst := posInj hn hs ht
    rw [hy] at ps
    change s % 2 = 0 at ps
    omega
  · simp only [blueIndex, he, Nat.even_iff, false_and, not_false_eq_true,
      true_and, false_or] at hc
    have hst := posEqOrEnds shape hs ht
    omega

variable [DecidableEq A] [DecidableEq J] {F blue : Finset (A × J)}

private theorem sameColorUnique (hc : IsTSMColoring F blue)
    (ha : (a, j) ∈ F) (hb : (b, j) ∈ F)
    (hcol : (a, j) ∈ blue ↔ (b, j) ∈ blue) : a = b := by
  obtain ⟨_, pieces, hdis, hcov, hpieces⟩ := hc
  obtain ⟨p, hp, i, hi⟩ := hcov _ ha
  obtain ⟨q, hq, k, hk⟩ := hcov _ hb
  have hpq : p = q := by
    have : Std.Symm (fun p q : List (A ⊕ J) => ∀ v ∈ p, v ∉ q) :=
      ⟨fun _ _ h v hv hv' => h v hv' hv⟩
    obtain ⟨_, _, _, _, hv⟩ := impPosition hi
    obtain ⟨_, _, _, _, hv'⟩ := impPosition hk
    by_contra hne
    exact hdis.forall hp hq hne _ (List.mem_of_getElem? hv) (List.mem_of_getElem? hv')
  subst q
  obtain ⟨hadj, hshape, hrule⟩ := hpieces p hp
  have he : i = k := by
    refine sameIndex ?_ (hshape.imp_left And.left) hi hk
      ((hrule i _ hi).symm.trans (hcol.trans (hrule k _ hk)))
    intro r hr
    obtain ⟨e, _, he⟩ := hadj r hr
    exact ⟨e, he⟩
  subst k
  exact (Prod.mk.inj (Option.some.inj (hi.symm.trans hk))).1

end Pieces

section Arrivals

variable {A J : Type} [DecidableEq A] [DecidableEq J] {n : ℕ}

private def neighbors (edges : Finset (A × J)) (j : J) : Finset A :=
  (edges.filter (fun e => e.2 = j)).image Prod.fst

private theorem mem_neighbors (edges : Finset (A × J)) (j : J) (a : A) :
    a ∈ neighbors edges j ↔ (a, j) ∈ edges := by
  simp [neighbors, Finset.mem_image]

private def candidates (blue red : Finset (A × J)) (j : J) (c : ℕ) : Finset A :=
  if c = 0 then neighbors blue j else if c = 1 then neighbors red j else ∅

private theorem candidateBound {F blue : Finset (A × J)} (hc : IsTSMColoring F blue)
    (j : J) (c : ℕ) : (candidates blue (F \ blue) j c).card ≤ 1 := by
  unfold candidates
  split_ifs
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [mem_neighbors] at ha hb
    exact sameColorUnique hc (hc.1 ha) (hc.1 hb) (iff_of_true ha hb)
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [mem_neighbors, Finset.mem_sdiff] at ha hb
    exact sameColorUnique hc ha.1 hb.1 (iff_of_false ha.2 hb.2)
  · simp

private def offered (blue red : Finset (A × J)) (a : A) (j : J) (c : ℕ) : Prop :=
  ((a, j) ∈ blue ∧ 1 ≤ c) ∨ ((a, j) ∈ red ∧ 2 ≤ c)

private theorem offered_next (blue red : Finset (A × J)) (a : A) (j : J) (c : ℕ) :
    offered blue red a j (c + 1) ↔
      offered blue red a j c ∨ a ∈ candidates blue red j c := by
  unfold offered candidates
  split_ifs <;> simp only [mem_neighbors, Finset.notMem_empty] <;> grind

private def advance (blue red : Finset (A × J)) (ω : Fin n → J)
    (st : (J → ℕ) × Finset A) (t : Fin n) : (J → ℕ) × Finset A :=
  let j := ω t
  let cand := candidates blue red j (st.1 j)
  (Function.update st.1 j (st.1 j + 1), if cand.card = 1 then st.2 ∪ cand else st.2)

private theorem advance_iff {F blue : Finset (A × J)} (hc : IsTSMColoring F blue)
    (ω : Fin n → J) (a : A) (st : (J → ℕ) × Finset A) (t : Fin n)
    (h : a ∈ st.2 ↔ ∃ j, offered blue (F \ blue) a j (st.1 j)) :
    a ∈ (advance blue (F \ blue) ω st t).2 ↔
      ∃ j, offered blue (F \ blue) a j ((advance blue (F \ blue) ω st t).1 j) := by
  have hu (s : Finset A) (hs : s.card ≤ 1) :
      (if s.card = 1 then st.2 ∪ s else st.2) = st.2 ∪ s := by
    by_cases he : s.card = 1
    · exact if_pos he
    · have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [hempty]
  dsimp only [advance]
  rw [hu _ (candidateBound hc _ _), Finset.mem_union, h]
  constructor
  · rintro (⟨j, hj⟩ | ha)
    · by_cases he : j = ω t
      · subst j
        exact ⟨ω t, by rw [Function.update_self, offered_next]; exact Or.inl hj⟩
      · exact ⟨j, by rw [Function.update_of_ne he]; exact hj⟩
    · exact ⟨ω t, by rw [Function.update_self, offered_next]; exact Or.inr ha⟩
  · rintro ⟨j, hj⟩
    by_cases he : j = ω t
    · subst j
      rw [Function.update_self, offered_next] at hj
      exact hj.imp_left (fun h' => ⟨ω t, h'⟩)
    · rw [Function.update_of_ne he] at hj
      exact Or.inl ⟨j, hj⟩

-- Both counts and the set of ads ever offered are maintained on every prefix.
private theorem runInvariant {F blue : Finset (A × J)} (hc : IsTSMColoring F blue)
    (ω : Fin n → J) (a : A) (l : List (Fin n)) (hl : l.Nodup) :
    let st := l.foldl (advance blue (F \ blue) ω) ((fun _ => 0), ∅)
    (∀ j, st.1 j = (l.toFinset.filter (fun t => ω t = j)).card) ∧
    (a ∈ st.2 ↔ ∃ j, offered blue (F \ blue) a j (st.1 j)) := by
  induction l using List.reverseRecOn with
  | nil => simp [offered]
  | append_singleton l t ih =>
    rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons] at hl
    obtain ⟨hx, ha⟩ := ih hl.2
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, advance_iff hc ω a _ t ha⟩
    intro j
    have ht : t ∉ l.toFinset.filter (fun s => ω s = j) := by simp [hl.1]
    have he : (l ++ [t]).toFinset = insert t l.toFinset := by
      ext s
      simp
    dsimp only [advance]
    rw [he, Finset.filter_insert]
    by_cases hj : j = ω t
    · subst j
      rw [Function.update_self, if_pos rfl, Finset.card_insert_of_notMem ht, hx]
    · rw [Function.update_of_ne hj, if_neg (Ne.symm hj), hx]

end Arrivals

theorem solution {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J]
    (E F blue : Finset (A × J)) (hF : IsMaxTwoMatching E F) (hc : IsTSMColoring F blue)
    (ω : Fin (Fintype.card J) → J) (a : A) :
    a ∈ tsmRun blue (F \ blue) ω ↔
      ∃ j : J, ((a, j) ∈ blue ∧ 1 ≤ (Finset.univ.filter (fun t => ω t = j)).card) ∨
        ((a, j) ∈ F \ blue ∧ 2 ≤ (Finset.univ.filter (fun t => ω t = j)).card) := by
  -- The coloring alone determines the assignment criterion.
  clear hF
  obtain ⟨hx, ha⟩ := runInvariant hc ω a _ (List.nodup_finRange _)
  simp only [hx, List.toFinset_finRange, offered] at ha
  exact ha
