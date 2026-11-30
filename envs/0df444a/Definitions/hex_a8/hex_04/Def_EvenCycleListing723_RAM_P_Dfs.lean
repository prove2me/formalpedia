-- Prove2me | Definitions.hex_a8.hex_04.Def_EvenCycleListing723_RAM_P_Dfs
-- name    : EvenCycleListing723_RAM_P_Dfs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:48:57.196488+00:00
-- url     : https://prove2.me/theorems/a8044b62-6685-46ee-8450-09ceafb02c8a
-- title:
--   Proofs: depth-first search over the surviving layered graph
-- statement:
--   The recursive search emits, without repetition, the canonical forms of all full colorful paths that pass the first-row test, within a cost linear in the number of completions.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

/-! ## Mathematics of the depth-first search -/

section dfsMath
variable {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ) (F : ℕ → ℕ → ℕ) (ci : ℕ) (A : Finset (Fin n))
  (u : Fin n)

theorem dfs_mem_listsLen {m : ℕ} {q : List (Fin n)} : q ∈ listsLen n m ↔ q.length = m := by
  unfold listsLen
  constructor
  · intro hq
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hq
    simp
  · rintro rfl
    exact Finset.mem_image.mpr ⟨q.get, Finset.mem_univ _, List.ofFn_get q⟩

theorem dfs_ledge_layv {x y : Fin n} (h : ledge G kk F ci A u x y) :
    layv G kk F ci A u y = layv G kk F ci A u x + 1 := h.2.2.2.2.2

theorem dfs_layv_root : layv G kk F ci A u u = 0 := by
  unfold layv; simp

theorem dfs_chain_map : ∀ (q : List (Fin n)) (y : Fin n), List.IsChain (ledge G kk F ci A u) (y :: q) →
    (y :: q).map (layv G kk F ci A u) = List.range' (layv G kk F ci A u y) (q.length + 1)
  | [], y, _ => by simp
  | z :: q, y, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.map_cons, dfs_chain_map q z h.2, dfs_ledge_layv G kk F ci A u h.1]
    simp [List.range'_succ]

theorem dfs_chain_Sv : ∀ (q : List (Fin n)) (y : Fin n), List.IsChain (ledge G kk F ci A u) (y :: q) →
    layv G kk F ci A u y + q.length = sC kk → Sv G kk F ci A u q.length y
  | [], y, _, h => by simpa [Sv] using h
  | z :: q, y, h, hl => by
    rw [List.isChain_cons_cons] at h
    have hz := dfs_ledge_layv G kk F ci A u h.1
    simp only [List.length_cons, Sv]
    exact ⟨by simpa using hl, h.1.2.2.2.2.1, z, h.1,
      dfs_chain_Sv q z h.2 (by simp at hl; omega)⟩

theorem dfs_Sv_chain : ∀ (t : ℕ) (y : Fin n), Sv G kk F ci A u t y →
    layv G kk F ci A u y + t = sC kk ∧
      ∃ q : List (Fin n), q.length = t ∧ List.IsChain (ledge G kk F ci A u) (y :: q)
  | 0, y, h => ⟨by simpa [Sv] using h, [], rfl, List.IsChain.singleton _⟩
  | t + 1, y, h => by
    simp only [Sv] at h
    obtain ⟨h1, _, z, hz, hs⟩ := h
    obtain ⟨_, q, hq, hc⟩ := dfs_Sv_chain t z hs
    exact ⟨h1, z :: q, by simp [hq], List.IsChain.cons_cons hz hc⟩

theorem dfs_mem_comps {x : Fin n} {q : List (Fin n)} :
    q ∈ compsFrom G kk F ci A u x ↔ q.length = sC kk + 1 - layv G kk F ci A u x ∧ q.head? = some x ∧
      List.IsChain (ledge G kk F ci A u) q := by
  unfold compsFrom; rw [Finset.mem_filter, dfs_mem_listsLen]

theorem dfs_mem_outSet {x y : Fin n} :
    y ∈ outSet G kk F ci A u x ↔ ledge G kk F ci A u x y ∧ surv G kk F ci A u y := by
  unfold outSet; simp

theorem dfs_comps_nonempty {y : Fin n} (h : surv G kk F ci A u y) :
    (compsFrom G kk F ci A u y).Nonempty := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨h1, q, hq, hc⟩ := dfs_Sv_chain G kk F ci A u t y ht
  exact ⟨y :: q, (dfs_mem_comps G kk F ci A u).mpr ⟨by simp; omega, rfl, hc⟩⟩

theorem dfs_comps_leaf {x : Fin n} (hx : layv G kk F ci A u x = sC kk) :
    compsFrom G kk F ci A u x = {[x]} := by
  ext q
  rw [dfs_mem_comps, Finset.mem_singleton, hx]
  constructor
  · rintro ⟨hl, hh, -⟩
    rcases q with _ | ⟨a, _ | ⟨b, q⟩⟩
    · simp at hh
    · simp at hh; rw [hh]
    · simp at hl
  · rintro rfl; exact ⟨by simp, rfl, List.IsChain.singleton _⟩

theorem dfs_comps_split {x : Fin n} (hx : layv G kk F ci A u x < sC kk) {q : List (Fin n)} :
    q ∈ compsFrom G kk F ci A u x ↔
      ∃ y ∈ outSet G kk F ci A u x, ∃ q' ∈ compsFrom G kk F ci A u y, q = x :: q' := by
  constructor
  · intro hq
    rw [dfs_mem_comps] at hq
    obtain ⟨hl, hh, hc⟩ := hq
    rcases q with _ | ⟨a, _ | ⟨y, q⟩⟩
    · simp at hh
    · simp at hl; omega
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [List.isChain_cons_cons] at hc
      have hy := dfs_ledge_layv G kk F ci A u hc.1
      simp only [List.length_cons] at hl
      refine ⟨y, (dfs_mem_outSet G kk F ci A u).mpr
        ⟨hc.1, q.length, dfs_chain_Sv G kk F ci A u q y hc.2 (by omega)⟩, y :: q,
        (dfs_mem_comps G kk F ci A u).mpr ⟨by simp; omega, rfl, hc.2⟩, rfl⟩
  · rintro ⟨y, hy, q', hq', rfl⟩
    rw [dfs_mem_outSet] at hy
    rw [dfs_mem_comps] at hq' ⊢
    obtain ⟨hl, hh, hc⟩ := hq'
    have hly := dfs_ledge_layv G kk F ci A u hy.1
    rcases q' with _ | ⟨b, q'⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨by simp at hl ⊢; omega, rfl, List.IsChain.cons_cons hy.1 hc⟩

theorem dfs_comps_card {x : Fin n} (hx : layv G kk F ci A u x < sC kk) :
    (compsFrom G kk F ci A u x).card =
      ∑ y ∈ outSet G kk F ci A u x, (compsFrom G kk F ci A u y).card := by
  have hdisj : ((outSet G kk F ci A u x : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun y => (compsFrom G kk F ci A u y).map ⟨List.cons x, List.cons_injective⟩) := by
    intro y1 _ y2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw1 hw2
    obtain ⟨q1, hq1, rfl⟩ := hw1
    obtain ⟨q2, hq2, he⟩ := hw2
    rw [List.cons.injEq] at he
    have h1 := ((dfs_mem_comps G kk F ci A u).mp hq1).2.1
    have h2 := ((dfs_mem_comps G kk F ci A u).mp hq2).2.1
    rw [he.2, h1] at h2
    exact hne (Option.some.inj h2)
  have : compsFrom G kk F ci A u x = (outSet G kk F ci A u x).disjiUnion _ hdisj := by
    ext q
    rw [dfs_comps_split G kk F ci A u hx, Finset.mem_disjiUnion]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, q', hq', rfl⟩; exact ⟨y, hy, q', hq', rfl⟩
    · rintro ⟨y, hy, q', hq', rfl⟩; exact ⟨y, hy, q', hq', rfl⟩
  rw [this, Finset.card_disjiUnion]
  simp

theorem dfs_canonical_perm {p : List (Fin n)} (hp : p ≠ []) : (canonical p).Perm p := by
  unfold canonical
  generalize hL : ((List.range p.length).flatMap fun i => [p.rotate i, p.reverse.rotate i]) = L
  have hmem : ∀ w ∈ L, w.Perm p := by
    intro w hw
    rw [← hL] at hw
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨i, -, rfl | rfl⟩ := hw
    · exact List.rotate_perm _ _
    · exact (List.rotate_perm _ _).trans (List.reverse_perm _)
  have hne : p.rotate 0 ∈ L := by
    rw [← hL]
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨0, List.length_pos_iff.mpr hp, by simp⟩
  have hperm := List.mergeSort_perm L (fun a b => compare a b != Ordering.gt)
  generalize List.mergeSort L (fun a b => compare a b != Ordering.gt) = M at hperm ⊢
  rcases M with _ | ⟨w, t⟩
  · have := List.perm_nil.mp hperm.symm
    rw [this] at hne; simp at hne
  · exact hmem w (hperm.subset (List.mem_cons_self))

theorem dfs_perm_eq {α β : Type} (f : α → β) {p1 p2 : List α} (hperm : p1.Perm p2)
    (hmap : p1.map f = p2.map f) (hnd : (p1.map f).Nodup) : p1 = p2 := by
  have hlen : p1.length = p2.length := hperm.length_eq
  apply List.ext_getElem hlen
  intro i h1 h2
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem (hperm.subset (List.getElem_mem h1))
  have hj1 : j < p1.length := by omega
  have e1 : (p1.map f)[j]'(by simpa using hj1) = f p2[j] := by
    rw [List.getElem_of_eq hmap]; simp
  have e2 : (p1.map f)[i]'(by simpa using h1) = (p1.map f)[j]'(by simpa using hj1) := by
    rw [e1, hji]; simp
  have hij : i = j := (hnd.getElem_inj_iff.mp e2)
  subst hij
  exact hji.symm

theorem dfs_canon_inj {p1 p2 : List (Fin n)} (f : Fin n → ℕ) (hp1 : p1 ≠ []) (hp2 : p2 ≠ [])
    (h1 : p1.map f = List.range p1.length) (h2 : p2.map f = List.range p2.length)
    (hc : canonical p1 = canonical p2) : p1 = p2 := by
  have hperm : p1.Perm p2 :=
    (dfs_canonical_perm hp1).symm.trans (hc ▸ dfs_canonical_perm hp2)
  refine dfs_perm_eq f hperm ?_ ?_
  · rw [h1, h2, hperm.length_eq]
  · rw [h1]; exact List.nodup_range

/-- Layer values along the path `u :: pre ++ q` are `0, 1, 2, …`. -/
theorem dfs_pos {pre q : List (Fin n)} {y : Fin n}
    (hpre : ∀ i (h : i < pre.length), layv G kk F ci A u pre[i] = i + 1)
    (hy : layv G kk F ci A u y = pre.length + 1) (hh : q.head? = some y)
    (hc : List.IsChain (ledge G kk F ci A u) q) :
    (u :: (pre ++ q)).map (layv G kk F ci A u) = List.range (u :: (pre ++ q)).length := by
  rcases q with _ | ⟨a, q⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hq := dfs_chain_map G kk F ci A u q a hc
  have hp : pre.map (layv G kk F ci A u) = List.range' 1 pre.length := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range']
    rw [hpre i (by simpa using h1)]; ring
  rw [List.map_cons, List.map_append, hq, hp, hy, dfs_layv_root, List.range_eq_range']
  rw [show pre.length + 1 = 1 + 1 * pre.length by ring, List.range'_append]
  simp only [List.length_cons, List.length_append]
  rw [List.range'_succ]

theorem dfs_mem_emDfs {pre : List (Fin n)} {x : Fin n} {w : List (Fin n)} :
    w ∈ emDfs G kk F ci A u pre x ↔ ∃ q ∈ compsFrom G kk F ci A u x,
      isFirst F ci (pre ++ q) ∧ canonical (u :: (pre ++ q)) = w := by
  unfold emDfs
  simp only [Finset.mem_image, Finset.mem_filter, and_assoc]

theorem dfs_disj {pre : List (Fin n)}
    (hpre : ∀ i (h : i < pre.length), layv G kk F ci A u pre[i] = i + 1)
    (S : Finset (Fin n)) (hS : ∀ y ∈ S, layv G kk F ci A u y = pre.length + 1) :
    ((S : Set (Fin n))).PairwiseDisjoint (emDfs G kk F ci A u pre) := by
  intro y1 hy1 y2 hy2 hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [dfs_mem_emDfs] at hw1 hw2
  obtain ⟨q1, hq1, -, rfl⟩ := hw1
  obtain ⟨q2, hq2, -, he⟩ := hw2
  rw [dfs_mem_comps] at hq1 hq2
  have e1 := dfs_pos G kk F ci A u hpre (hS y1 hy1) hq1.2.1 hq1.2.2
  have e2 := dfs_pos G kk F ci A u hpre (hS y2 hy2) hq2.2.1 hq2.2.2
  have := dfs_canon_inj (layv G kk F ci A u) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) e2 e1 he
  simp only [List.cons.injEq, List.append_cancel_left_eq, true_and] at this
  have h1 := hq1.2.1
  rw [← this, hq2.2.1] at h1
  exact hne (Option.some.inj h1).symm

theorem dfs_pos_snoc {pre : List (Fin n)} {x : Fin n}
    (hpre : ∀ i (h : i < pre.length), layv G kk F ci A u pre[i] = i + 1)
    (hx : layv G kk F ci A u x = pre.length + 1) :
    ∀ i (h : i < (pre ++ [x]).length), layv G kk F ci A u (pre ++ [x])[i] = i + 1 := by
  intro i h
  rw [List.getElem_append]
  split_ifs with h'
  · exact hpre i h'
  · simp at h
    have : i = pre.length := by omega
    subst this; simpa using hx

theorem dfs_emDfs_val {pre : List (Fin n)} {x : Fin n}
    (hpre : ∀ i (h : i < pre.length), layv G kk F ci A u pre[i] = i + 1)
    (hx : layv G kk F ci A u x = pre.length + 1) (hlt : layv G kk F ci A u x < sC kk) :
    (emDfs G kk F ci A u pre x).val =
      ∑ y ∈ outSet G kk F ci A u x, (emDfs G kk F ci A u (pre ++ [x]) y).val := by
  have hdisj := dfs_disj G kk F ci A u (dfs_pos_snoc G kk F ci A u hpre hx) (outSet G kk F ci A u x)
    (fun y hy => by
      rw [dfs_ledge_layv G kk F ci A u ((dfs_mem_outSet G kk F ci A u).mp hy).1, hx]; simp)
  have : emDfs G kk F ci A u pre x = (outSet G kk F ci A u x).disjiUnion _ hdisj := by
    ext w
    rw [Finset.mem_disjiUnion, dfs_mem_emDfs]
    constructor
    · rintro ⟨q, hq, hf, rfl⟩
      obtain ⟨y, hy, q', hq', rfl⟩ := (dfs_comps_split G kk F ci A u hlt).mp hq
      refine ⟨y, hy, (dfs_mem_emDfs G kk F ci A u).mpr ⟨q', hq', ?_, ?_⟩⟩
      · simpa using hf
      · simp
    · rintro ⟨y, hy, hw⟩
      obtain ⟨q', hq', hf, rfl⟩ := (dfs_mem_emDfs G kk F ci A u).mp hw
      refine ⟨x :: q', (dfs_comps_split G kk F ci A u hlt).mpr ⟨y, hy, q', hq', rfl⟩, ?_, ?_⟩
      · simpa using hf
      · simp
  rw [this, Finset.disjiUnion_val]
  rfl

theorem dfs_emDfs_leaf {pre : List (Fin n)} {x : Fin n} (hx : layv G kk F ci A u x = sC kk) :
    emDfs G kk F ci A u pre x =
      if isFirst F ci (pre ++ [x]) then {canonical (u :: (pre ++ [x]))} else ∅ := by
  unfold emDfs
  rw [dfs_comps_leaf G kk F ci A u hx, Finset.filter_singleton]
  split_ifs <;> simp

theorem dfs_emCol_val (hs : 1 ≤ sC kk) :
    (emCol G kk F ci A u).val = ∑ x ∈ Finset.univ.filter (fun x : Fin n =>
      layv G kk F ci A u x = 1 ∧ surv G kk F ci A u x), (emDfs G kk F ci A u [] x).val := by
  have hdisj := dfs_disj G kk F ci A u (pre := []) (fun i h => absurd h (Nat.not_lt_zero _))
    (Finset.univ.filter (fun x : Fin n => layv G kk F ci A u x = 1 ∧ surv G kk F ci A u x))
    (fun y hy => by simp at hy; simp [hy.1])
  have : emCol G kk F ci A u = Finset.disjiUnion _ _ hdisj := by
    ext w
    rw [Finset.mem_disjiUnion]
    unfold emCol fullPaths
    simp only [Finset.mem_image, Finset.mem_filter, dfs_mem_listsLen, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, ⟨⟨hl, x, hh, hx1, x', hh', hl', hc⟩, hf⟩, rfl⟩
      rw [hh] at hh'; cases hh'
      rcases q with _ | ⟨a, q⟩
      · simp at hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨a, ⟨hx1, q.length, dfs_chain_Sv G kk F ci A u q a hc (by simp at hl; omega)⟩,
        (dfs_mem_emDfs G kk F ci A u).mpr ⟨a :: q, (dfs_mem_comps G kk F ci A u).mpr
          ⟨by rw [hx1, hl]; omega, rfl, hc⟩, by simpa using hf, by simp⟩⟩
    · rintro ⟨x, ⟨hx1, -⟩, hw⟩
      obtain ⟨q, hq, hf, rfl⟩ := (dfs_mem_emDfs G kk F ci A u).mp hw
      rw [dfs_mem_comps, hx1] at hq
      refine ⟨q, ⟨⟨by omega, x, hq.2.1, hx1, x, hq.2.1, by omega, hq.2.2⟩, by simpa using hf⟩,
        by simp⟩
  rw [this, Finset.disjiUnion_val]
  rfl

end dfsMath

/-! ## Helpers for the program proofs -/


theorem dfs_sC_le (c : Ctx) : (sC c.kk : ℤ) ≤ c.B := by
  have : sC c.kk ≤ KC c.kk := by
    unfold KC sC
    have := Nat.le_add_right (nDig c.kk + 4 * c.kk + 100) (2 ^ (2 * c.kk - 1 - 1))
    omega
  exact le_trans (by exact_mod_cast this) c.hKC

theorem dfs_NF_le (c : Ctx) : (NFof c.kk c.n : ℤ) ≤ c.B := by
  have h := c.hNF
  have h0 : (0:ℤ) ≤ ((Nat.clog 2 c.n) ^ (sC c.kk - 1) * sC c.kk ^ (2 ^ (sC c.kk - 1)) : ℤ) := by
    positivity
  have h1 := mul_nonneg h0 (Nat.cast_nonneg (α := ℤ) c.n)
  simp only [NFof, Lof]; push_cast
  nlinarith

theorem dfs_outOK_of {n kk : ℕ} {m m' : ℕ → ℤ} {O : List (List (Fin n))} (h : OutOK m kk O)
    (h13 : ar n m' 13 2 = ar n m 13 2) (h14 : ∀ i, ar n m' 14 i = ar n m 14 i) : OutOK m' kk O := by
  obtain ⟨a, b, c'⟩ := h
  exact ⟨h13.trans a, b, fun i hi => (h14 _).trans (c' i hi)⟩

theorem dfs_same_ar {n : ℕ} {rs : List ℕ} {m m' : ℕ → ℤ} (h : Same n rs m m') {r : ℕ} (hr : r < 20)
    (hn : r ∉ rs) (i : ℕ) : ar n m' r i = ar n m r i := h.2 r hr hn i

theorem dfs_pre_transfer (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) {m m' : ℕ → ℤ} (h : DfsPre c G F A u ci m)
    (hs : Same c.n [12, 13, 14] m m') (h0 : ar c.n m' 12 0 = u.val) : DfsPre c G F A u ci m' := by
  have hr : ∀ r, r < 12 → ∀ i, ar c.n m' r i = ar c.n m r i := fun r hr i =>
    hs.2 r (by omega) (by simp; omega) i
  obtain ⟨⟨hin, hadj, hu, hbfs, hfam, hF, -⟩, hci, hol, h67⟩ := h
  refine ⟨⟨?_, ?_, hu, ?_, ?_, hF, h0⟩, hci, ?_, ?_⟩
  · intro v w
    have hv := v.isLt; have hw := w.isLt
    rw [hs.1 _ (by nlinarith)]
    exact hin v w
  · unfold AdjOK adjList at *
    simp only [hr 0 (by norm_num), hr 1 (by norm_num), hr 2 (by norm_num), hr 3 (by norm_num)]
    exact hadj
  · unfold BfsOK at *; simp only [hr 4 (by norm_num)]; exact hbfs
  · unfold FamOK at *; simp only [hr 11 (by norm_num)]; exact hfam
  · unfold OutListsOK outList at *; simp only [hr 8 (by norm_num), hr 9 (by norm_num)]; exact hol
  · intro y; rw [hr 6 (by norm_num), hr 7 (by norm_num)]; exact h67 y

theorem dfs_room_mono (c : Ctx) {O O' : List (List (Fin c.n))} {e e' : ℕ} (h : RoomOK c O e)
    (hle : O'.length + e' ≤ O.length + e) : RoomOK c O' e' := by
  unfold RoomOK at *
  have : ((O'.length + e' : ℕ) : ℤ) ≤ ((O.length + e : ℕ) : ℤ) := by exact_mod_cast hle
  have hk : (0:ℤ) ≤ 2 * c.kk := by positivity
  nlinarith

theorem dfs_layv_le {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ) (F : ℕ → ℕ → ℕ) (ci : ℕ)
    (A : Finset (Fin n)) (u : Fin n) (hF : ∀ ci v, F ci v < sC kk) (y : Fin n) :
    layv G kk F ci A u y ≤ sC kk := by
  unfold layv; have := hF ci y.val; split_ifs <;> omega

theorem dfs_list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ b, ((List.range b).map f).sum = ∑ j ∈ Finset.range b, f j
  | 0 => by simp
  | b + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, dfs_list_sum_range f b,
      Finset.sum_range_succ]
    simp

theorem dfs_kk2 (c : Ctx) : 3 ≤ sC c.kk := by have := c.hk; unfold sC; omega

/-! ## dfs -/

theorem dfs_step (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (hcomp : ∀ O q, S_complete c F ci O u q) (O : List (List (Fin c.n)))
    (pre : List (Fin c.n)) (x : Fin c.n)
    (IH : pre.length + 1 < sC c.kk → ∀ O' y, S_dfs c G F A u ci O' (pre ++ [x]) y) :
    S_dfs c G F A u ci O pre x := by
  intro hargs d m hd hstd hpre
  obtain ⟨hdp, hout, hroom, hp0, hpi, hlx, hsx, hlpre, hchain⟩ := hpre
  have hB0 := c.B_nonneg
  have hF := hdp.1.2.2.2.2.2.1
  have hlxs := dfs_layv_le G c.kk F ci A u hF x
  have hsB := dfs_sC_le c
  have hNF := dfs_NF_le c
  have hci := hdp.2.1
  have hnB := c.n_le
  have hs3 := dfs_kk2 c
  have hxn : (x.val : ℤ) < c.n := by exact_mod_cast x.isLt
  have hlocs : ∀ z, 0 ≤ frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]) z ∧
      frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]) z ≤ c.B :=
    frame_bnd _ (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨le_rfl, hB0⟩
      · exact hargs _ (by simp)
      · exact hargs _ (by simp)
      · exact hargs _ (by simp)) hB0
  have hPB0 : PB c.B ⟨frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]), m⟩ :=
    ⟨hlocs, hstd.1⟩
  have hf1 : frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]) 1 = pre.length + 1 := rfl
  have hf2 : frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]) 2 = x.val := rfl
  have hf3 : frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]) 3 = ci := rfl
  have haddr : (ECL.A 12 (V 1)).val ⟨frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]), m⟩
      = (cell c.n 12 (pre.length + 1) : ℤ) :=
    val_A_nat hstd.2 12 (V 1) (pre.length + 1) (by simp only [val_V, hf1]; push_cast; ring)
  have hK : 10000 ≤ dfsCost c G F A u ci x := by unfold dfsCost K; omega
  beta_reduce
  unfold dfsB
  refine Ends.seq' 15 (dfsCost c G F A u ci x - 15) ?_ (by omega)
  unfold wr
  refine Ends.store' (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) trivial
    (by rw [haddr]; exact c.addr (by norm_num) (by push_cast; omega)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega)) ?_
  rw [haddr]
  simp only [Int.toNat_natCast, val_V, hf2]
  set m1 := Function.update m (cell c.n 12 (pre.length + 1)) ((x.val : ℕ) : ℤ) with hm1
  have hstd1 : Std c m1 := Std.store hstd (by positivity) (by omega)
  have hsame1 : Same c.n [12, 13, 14] m m1 := Same.store (by simp) (by norm_num) _ _
  have h12 : ∀ i, i ≠ pre.length + 1 → ar c.n m1 12 i = ar c.n m 12 i := fun i hi =>
    ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hi)
  have h12x : ar c.n m1 12 (pre.length + 1) = x.val := ar_update_same _ _
  have hPB1 : PB c.B ⟨frame (0 :: [((pre.length : ℤ) + 1), ((x.val : ℕ) : ℤ), (ci : ℤ)]), m1⟩ :=
    ⟨hlocs, hstd1.1⟩
  have h1x : ∀ r, r ≠ 12 → r < 20 → ∀ i, ar c.n m1 r i = ar c.n m r i := fun r hr hr' i =>
    ar_update_ne (by norm_num) hr' _ _ (Or.inl hr)
  refine Ends.ite' (dfsCost c G F A u ci x - 15 - 4)
    (Cond.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega))
  · -- leaf: complete
    intro hc
    simp only [Cond.Holds, val_V, val_C, hf1] at hc
    have hleaf : pre.length + 1 = sC c.kk := by exact_mod_cast hc
    have hq_len : (pre ++ [x]).length = sC c.kk := by simp; omega
    have hlxs' : layv G c.kk F ci A u x = sC c.kk := by omega
    have hcard : (emDfs G c.kk F ci A u pre x).card = if isFirst F ci (pre ++ [x]) then 1 else 0 := by
      rw [dfs_emDfs_leaf G c.kk F ci A u hlxs']; split_ifs <;> simp
    have hposq := dfs_pos G c.kk F ci A u hlpre hlx (q := [x]) rfl (List.IsChain.singleton _)
    have hnd : (u :: (pre ++ [x])).Nodup := List.Nodup.of_map _ (hposq ▸ List.nodup_range)
    have hciB : (ci : ℤ) ≤ c.B := by
      have : (ci : ℤ) < NFof c.kk c.n := by exact_mod_cast hci
      omega
    refine SpecP.call (hcomp O (pre ++ [x])) (p := pComplete) rfl (by omega) (by omega)
      (by simp [V]) rfl (by simp; omega) hstd1 ?_ ?_ ?_
    · refine ⟨dfs_outOK_of hout (h1x 13 (by norm_num) (by norm_num) 2)
        (h1x 14 (by norm_num) (by norm_num)), hcard ▸ hroom, hq_len, hnd, ?_, hci, ?_, ?_⟩
      · have hfam := hdp.1.2.2.2.2.1
        unfold FamOK at *
        intro c' hc' v hv
        rw [h1x 11 (by norm_num) (by norm_num)]; exact hfam c' hc' v hv
      · rw [h12 0 (by omega)]; exact hp0
      · intro i hi
        rw [List.getElem_append]
        split_ifs with h'
        · rw [h12 _ (by omega)]; exact hpi i h'
        · have : i = pre.length := by simp at hi; omega
          subst this
          simp [h12x]
    · intro m' r hstd' hr0 hrB hpost
      obtain ⟨hs', h13', hout'⟩ := hpost
      refine ⟨hstd', by simpa using hr0, by simpa using hrB,
        hsame1.trans (hs'.mono (fun a ha => by simp at ha ⊢; omega)), ?_, ?_, ?_⟩
      · intro i hi
        rw [h13' i hi, h1x 13 (by norm_num) (by norm_num)]
      · intro i hi
        rw [dfs_same_ar hs' (by norm_num) (by simp) i, h12 i (by omega)]
      · rw [dfs_emDfs_leaf G c.kk F ci A u hlxs']
        split_ifs at hout' ⊢ with hfst
        · exact ⟨[canonical (u :: (pre ++ [x]))], hout', by simp⟩
        · exact ⟨[], by simpa using hout', by simp⟩
    · have hbig : K * (sC c.kk + 2) * (ci + c.kk + 2) + 100 ≤
          K * (sC c.kk + 2) * (ci + c.kk + 3) * 2 * 1 := by
        have hP : 100 ≤ K * (sC c.kk + 2) := by simp only [K]; omega
        have h2 : K * (sC c.kk + 2) * (ci + c.kk + 3) * 2 * 1 = K * (sC c.kk + 2) * (ci + c.kk + 2) +
            K * (sC c.kk + 2) * (ci + c.kk + 2) + 2 * (K * (sC c.kk + 2)) := by ring
        omega
      simp only [dfsCost, hlxs', dfs_comps_leaf G c.kk F ci A u hlxs', Finset.card_singleton,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, V]
      have e : sC c.kk + 2 - sC c.kk = 2 := by omega
      rw [e]
      omega
  · intro hc
    simp only [Cond.Holds, val_V, val_C, hf1] at hc
    have hlt : pre.length + 1 < sC c.kk := by
      have : pre.length + 1 ≠ sC c.kk := fun h => hc (by exact_mod_cast h)
      omega
    have hlt' : layv G c.kk F ci A u x < sC c.kk := by omega
    obtain ⟨h9nn, hond, horng, homem⟩ := hdp.2.2.1 x
    set b := (ar c.n m 9 x).toNat with hb
    have hbz : (b : ℤ) = ar c.n m 9 x := Int.toNat_of_nonneg h9nn
    let yOf : ℕ → Fin c.n := fun j =>
      if h : (ar c.n m 8 (x.val * c.n + j)).toNat < c.n then ⟨_, h⟩ else x
    have hyv : ∀ j < b, ((yOf j).val : ℤ) = ar c.n m 8 (x.val * c.n + j) := by
      intro j hj
      have hmem : ar c.n m 8 (x.val * c.n + j) ∈ outList c.n m x := by
        unfold outList; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      obtain ⟨h0, hlt0⟩ := horng _ hmem
      have : (ar c.n m 8 (x.val * c.n + j)).toNat < c.n := by omega
      simp only [yOf, dif_pos this]; exact Int.toNat_of_nonneg h0
    have hys_map : ((List.range b).map yOf).map (fun y : Fin c.n => (y.val : ℤ)) = outList c.n m x := by
      unfold outList; rw [List.map_map]; apply List.map_congr_left
      intro j hj; exact hyv j (List.mem_range.mp hj)
    have hys_nd : ((List.range b).map yOf).Nodup := List.Nodup.of_map _ (hys_map ▸ hond)
    have hys_mem : ∀ y, y ∈ (List.range b).map yOf ↔ y ∈ outSet G c.kk F ci A u x := by
      intro y
      rw [← (homem y).trans ⟨fun h => h.2, fun h => ⟨hsx, h⟩⟩, ← hys_map]
      constructor
      · intro h; exact List.mem_map_of_mem h
      · intro h
        obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h
        have : z = y := Fin.ext (by exact_mod_cast hzy)
        rw [← this]; exact hz
    have hys_fs : ((List.range b).map yOf).toFinset = outSet G c.kk F ci A u x := by
      ext y; rw [List.mem_toFinset, hys_mem]
    have hsum : ∀ {M : Type} [AddCommMonoid M] (g : Fin c.n → M),
        ∑ j ∈ Finset.range b, g (yOf j) = ∑ y ∈ outSet G c.kk F ci A u x, g y := by
      intro M _ g
      rw [← hys_fs, List.sum_toFinset g hys_nd, List.map_map, dfs_list_sum_range]
      rfl
    have hbcard : b = (outSet G c.kk F ci A u x).card := by
      rw [← hys_fs, List.toFinset_card_of_nodup hys_nd]; simp
    have hyo : ∀ j < b, yOf j ∈ outSet G c.kk F ci A u x := fun j hj =>
      (hys_mem _).mp (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    have hly : ∀ y ∈ outSet G c.kk F ci A u x, layv G c.kk F ci A u y = pre.length + 1 + 1 := by
      intro y hy
      rw [dfs_ledge_layv G c.kk F ci A u ((dfs_mem_outSet G c.kk F ci A u).mp hy).1, hlx]
    have hval := dfs_emDfs_val G c.kk F ci A u hlpre hlx hlt'
    have hcardsum : (emDfs G c.kk F ci A u pre x).card =
        ∑ j ∈ Finset.range b, (emDfs G c.kk F ci A u (pre ++ [x]) (yOf j)).card := by
      rw [hsum (fun y => (emDfs G c.kk F ci A u (pre ++ [x]) y).card), Finset.card_def, hval,
        Multiset.card_sum]
      rfl
    have hpos' := dfs_pos_snoc G c.kk F ci A u hlpre hlx
    have h9B : (b : ℤ) ≤ c.B := by rw [hbz]; exact (hstd.1 _).2
    -- the loop
    let I : ℕ → State → Prop := fun j σ' =>
      σ'.loc 4 = j ∧ σ'.loc 1 = pre.length + 1 ∧ σ'.loc 2 = x.val ∧ σ'.loc 3 = ci ∧
      (∀ z, 0 ≤ σ'.loc z ∧ σ'.loc z ≤ c.B) ∧ Std c σ'.mem ∧ Same c.n [12, 13, 14] m σ'.mem ∧
      (∀ i, i ≠ 2 → ar c.n σ'.mem 13 i = ar c.n m 13 i) ∧
      (∀ i ≤ pre.length + 1, ar c.n σ'.mem 12 i = ar c.n m1 12 i) ∧
      ∃ Oa : List (List (Fin c.n)), OutOK σ'.mem c.kk (O ++ Oa) ∧
        (Multiset.ofList Oa) = ∑ l ∈ Finset.range j, (emDfs G c.kk F ci A u (pre ++ [x]) (yOf l)).val
    refine Ends.forL' 0 b (Nat.zero_le _) I (fun j => 26 + dfsCost c G F A u ci (yOf j))
      (Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    · -- init
      refine ⟨by simp, by simp [hf1], by simp [hf2], by simp [hf3],
        locs_update hlocs 4 (by simp) (by simp [hB0]), hstd1, hsame1,
        fun i hi => h1x 13 (by norm_num) (by norm_num) i, fun i _ => rfl, [], ?_, by simp⟩
      simpa using dfs_outOK_of hout (h1x 13 (by norm_num) (by norm_num) 2)
        (h1x 14 (by norm_num) (by norm_num))
    · -- test
      intro j σ' _ _ hI
      obtain ⟨h4, h1, h2, h3, hloc, hst, hsm, -, -, -⟩ := hI
      refine ⟨h4, Expr.safe ⟨hloc, hst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), ?_⟩
      rw [val_rdE hst.2 9 (V 2) x (by simp [h2]), arr_eq_ar, dfs_same_ar hsm (by norm_num) (by simp),
        ← hbz]
    · intro j σ' _ hj _
      exact c.small_word (by push_cast; omega)
    · -- body
      intro j σ' _ hj hI
      obtain ⟨h4, h1, h2, h3, hloc, hst, hsm, h13', h12', Oa, hOa, hOam⟩ := hI
      have hPB : PB c.B σ' := ⟨hloc, hst.1⟩
      have hyj := hyo j hj
      have hyj' := (dfs_mem_outSet G c.kk F ci A u).mp hyj
      have hlyj := hly _ hyj
      have haddr8 : (V 2 *' nE +' V 4).val σ' = ((x.val * c.n + j : ℕ) : ℤ) := by
        simp [h2, h4, hst.2]
      have hval8 : (rdE 8 (V 2 *' nE +' V 4)).val σ' = ((yOf j).val : ℤ) := by
        rw [val_rdE hst.2 8 _ _ haddr8, arr_eq_ar, dfs_same_ar hsm (by norm_num) (by simp),
          hyv j hj]
      have hOalen : Oa.length = ∑ l ∈ Finset.range j,
          (emDfs G c.kk F ci A u (pre ++ [x]) (yOf l)).card := by
        rw [← Multiset.coe_card, hOam, Multiset.card_sum]; rfl
      have hpart : ∑ l ∈ Finset.range (j + 1), (emDfs G c.kk F ci A u (pre ++ [x]) (yOf l)).card ≤
          (emDfs G c.kk F ci A u pre x).card := by
        rw [hcardsum]
        exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [Finset.sum_range_succ] at hpart
      refine SpecP.call (IH hlt (O ++ Oa) (yOf j)) (p := pDfs) rfl (by simp; omega) (by omega) ?_ ?_ ?_
        hst ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega))
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
        · exact Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
        · simp [V]
      · simp only [List.map_cons, List.map_nil, hval8]
        simp [h1, h3]
      · have hyn : ((yOf j).val : ℤ) < c.n := by exact_mod_cast (yOf j).isLt
        have hciB : (ci : ℤ) ≤ c.B := by
          have : (ci : ℤ) < NFof c.kk c.n := by exact_mod_cast hci
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.length_append, List.length_cons,
          List.length_nil]
        rintro a (rfl | rfl | rfl)
        · constructor <;> push_cast <;> omega
        · constructor <;> omega
        · constructor <;> omega
      · refine ⟨dfs_pre_transfer c G F A u ci hdp hsm ?_, hOa, dfs_room_mono c hroom ?_, ?_, ?_,
          by rw [hlyj]; simp, hyj'.2, hpos', ?_⟩
        · rw [h12' 0 (by omega), h12 0 (by omega)]; exact hp0
        · simp only [List.length_append]; omega
        · rw [h12' 0 (by omega), h12 0 (by omega)]; exact hp0
        · intro i hi
          rw [h12' (i + 1) (by simp at hi; omega), List.getElem_append]
          split_ifs with h'
          · rw [h12 _ (by omega)]; exact hpi i h'
          · have : i = pre.length := by simp at hi; omega
            subst this
            simp [h12x]
        · rw [List.isChain_append]
          refine ⟨hchain, List.IsChain.singleton _, ?_⟩
          intro a ha c' hc'
          simp at ha hc'
          rw [← ha, ← hc']; exact hyj'.1
      · intro m'' r hstd'' hr0 hrB hpost
        obtain ⟨hs'', h13'', h12'', Oc, hOc, hOcm⟩ := hpost
        refine ⟨by simp [h4], by simp, by simp [h1], by simp [h2], by simp [h3],
          locs_update (locs_update hloc 0 hr0 hrB) 4 (by positivity) (by push_cast; omega),
          hstd'', hsm.trans hs'', fun i hi => (h13'' i hi).trans (h13' i hi), ?_, Oa ++ Oc, ?_, ?_⟩
        · intro i hi
          rw [h12'' i (by simp; omega), h12' i hi]
        · simpa using hOc
        · rw [← Multiset.coe_add, hOam, hOcm, Finset.sum_range_succ]
    · -- exit
      intro σ' hI
      obtain ⟨-, -, -, -, hloc, hst, hsm, h13', h12', Oa, hOa, hOam⟩ := hI
      refine ⟨hst, (hloc 0).1, (hloc 0).2, hsm, h13', fun i hi => ?_, Oa, hOa, ?_⟩
      · rw [h12' i (by omega), h12 i (by omega)]
      · rw [hOam, hval]; exact hsum (fun y => (emDfs G c.kk F ci A u (pre ++ [x]) y).val)
    · -- cost
      have hNsum := dfs_comps_card G c.kk F ci A u hlt'
      have hbN : b ≤ (compsFrom G c.kk F ci A u x).card := by
        rw [hbcard, hNsum, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum (fun y hy => Finset.card_pos.mpr
          (dfs_comps_nonempty G c.kk F ci A u ((dfs_mem_outSet G c.kk F ci A u).mp hy).2))
      have hcy : ∀ y ∈ outSet G c.kk F ci A u x, dfsCost c G F A u ci y =
          K * (sC c.kk + 2) * (ci + c.kk + 3) * (sC c.kk - pre.length) *
            (compsFrom G c.kk F ci A u y).card + K := by
        intro y hy
        simp only [dfsCost]; rw [hly y hy]
        have : sC c.kk + 2 - (pre.length + 1 + 1) = sC c.kk - pre.length := by omega
        rw [this]
      have hsc : ∑ j ∈ Finset.range b, dfsCost c G F A u ci (yOf j) =
          K * (sC c.kk + 2) * (ci + c.kk + 3) * (sC c.kk - pre.length) *
            (compsFrom G c.kk F ci A u x).card + K * b := by
        rw [hsum (dfsCost c G F A u ci), Finset.sum_congr rfl hcy, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← hNsum, Finset.sum_const, smul_eq_mul, ← hbcard]
        ring
      have hdx : dfsCost c G F A u ci x =
          K * (sC c.kk + 2) * (ci + c.kk + 3) * (sC c.kk - pre.length) *
            (compsFrom G c.kk F ci A u x).card +
          K * (sC c.kk + 2) * (ci + c.kk + 3) * (compsFrom G c.kk F ci A u x).card + K := by
        simp only [dfsCost]; rw [hlx]
        have : sC c.kk + 2 - (pre.length + 1) = sC c.kk - pre.length + 1 := by omega
        rw [this]; ring
      have hM : (47 + K) * b ≤
          K * (sC c.kk + 2) * (ci + c.kk + 3) * (compsFrom G c.kk F ci A u x).card := by
        have h5 : 47 + K ≤ K * (sC c.kk + 2) * (ci + c.kk + 3) := by
          have h' : K * (sC c.kk + 2) ≤ K * (sC c.kk + 2) * (ci + c.kk + 3) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have : 47 + K ≤ K * (sC c.kk + 2) := by simp only [K]; omega
          omega
        exact Nat.mul_le_mul h5 hbN
      rw [← Finset.range_eq_Ico]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hsc]
      rw [hdx]
      generalize K * (sC c.kk + 2) * (ci + c.kk + 3) * (sC c.kk - pre.length) *
            (compsFrom G c.kk F ci A u x).card = P1 at *
      generalize K * (sC c.kk + 2) * (ci + c.kk + 3) * (compsFrom G c.kk F ci A u x).card = P2 at *
      have hKv : K = 10000 := rfl
      rw [hKv] at hM ⊢
      (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega)


theorem dfs_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (hcomp : ∀ O q, S_complete c F ci O u q) :
    ∀ (O : List (List (Fin c.n))) (pre : List (Fin c.n)) (x : Fin c.n), S_dfs c G F A u ci O pre x := by
  suffices h : ∀ N, ∀ (pre : List (Fin c.n)), sC c.kk - pre.length = N →
      ∀ O x, S_dfs c G F A u ci O pre x by
    intro O pre x; exact h _ pre rfl O x
  intro N
  induction N with
  | zero =>
    intro pre hN O x
    exact dfs_step c G F A u ci hcomp O pre x (fun h => absurd h (by omega))
  | succ N ih =>
    intro pre hN O x
    exact dfs_step c G F A u ci hcomp O pre x
      (fun h O' y => ih (pre ++ [x]) (by simp; omega) O' y)

/-! ## runDfs -/

noncomputable def dfsGen {n : ℕ} {M : Type} [AddCommMonoid M] (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → M) (l : ℕ) : M :=
  if h : l < n then (if p ⟨l, h⟩ then f ⟨l, h⟩ else 0) else 0

theorem dfsGen_sum {n : ℕ} {M : Type} [AddCommMonoid M] (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → M) :
    ∑ l ∈ Finset.range n, dfsGen p f l = ∑ x ∈ Finset.univ.filter p, f x := by
  rw [← Fin.sum_univ_eq_sum_range (fun l => dfsGen p f l) n, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp [dfsGen, x.isLt]

theorem dfsGen_pos {n : ℕ} {M : Type} [AddCommMonoid M] (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → M) {l : ℕ} (h : l < n) (hp : p ⟨l, h⟩) : dfsGen p f l = f ⟨l, h⟩ := by
  simp [dfsGen, h, hp]

theorem dfsGen_neg {n : ℕ} {M : Type} [AddCommMonoid M] (p : Fin n → Prop) [DecidablePred p]
    (f : Fin n → M) {l : ℕ} (h : l < n) (hp : ¬ p ⟨l, h⟩) : dfsGen p f l = 0 := by
  simp [dfsGen, h, hp]

theorem runDfs_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (hdfs : ∀ O pre x, S_dfs c G F A u ci O pre x) :
    ∀ O, S_runDfs c G F A u ci O := by
  intro O hargs d m hd hstd hpre
  obtain ⟨hdp, hout, hroom⟩ := hpre
  have hB0 := c.B_nonneg
  have hs3 := dfs_kk2 c
  have hnB := c.n_le
  have hNF := dfs_NF_le c
  have hci := hdp.2.1
  have hciB : (ci : ℤ) ≤ c.B := by
    have : (ci : ℤ) < NFof c.kk c.n := by exact_mod_cast hci
    omega
  have hp0 : ar c.n m 12 0 = u.val := hdp.1.2.2.2.2.2.2
  have hlocs : ∀ z, 0 ≤ frame (0 :: [(ci : ℤ)]) z ∧ frame (0 :: [(ci : ℤ)]) z ≤ c.B :=
    frame_bnd _ (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨le_rfl, hB0⟩
      · exact ⟨by positivity, hciB⟩) hB0
  have hPB0 : PB c.B ⟨frame (0 :: [(ci : ℤ)]), m⟩ := ⟨hlocs, hstd.1⟩
  have hf1 : frame (0 :: [(ci : ℤ)]) 1 = ci := rfl
  let p : Fin c.n → Prop := fun x => layv G c.kk F ci A u x = 1 ∧ surv G c.kk F ci A u x
  have hcol := dfs_emCol_val G c.kk F ci A u (by omega)
  have hcolcard : (emCol G c.kk F ci A u).card =
      ∑ l ∈ Finset.range c.n, dfsGen p (fun x => (emDfs G c.kk F ci A u [] x).card) l := by
    rw [dfsGen_sum, Finset.card_def, hcol, Multiset.card_sum]
    rfl
  beta_reduce
  unfold runDfsB
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.loc 2 = j ∧ σ'.loc 1 = ci ∧
    (∀ z, 0 ≤ σ'.loc z ∧ σ'.loc z ≤ c.B) ∧ Std c σ'.mem ∧ Same c.n [12, 13, 14] m σ'.mem ∧
    (∀ i, i ≠ 2 → ar c.n σ'.mem 13 i = ar c.n m 13 i) ∧ ar c.n σ'.mem 12 0 = ar c.n m 12 0 ∧
    ∃ Oa : List (List (Fin c.n)), OutOK σ'.mem c.kk (O ++ Oa) ∧
      (Multiset.ofList Oa) = ∑ l ∈ Finset.range j, dfsGen p (fun x => (emDfs G c.kk F ci A u [] x).val) l
  refine Ends.forL' 0 c.n (Nat.zero_le _) I (fun j => 60 + dfsGen p (dfsCost c G F A u ci) j)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [hf1], locs_update hlocs 2 (by simp) (by simp [hB0]), hstd,
      Same.refl _ _ _, fun i _ => rfl, rfl, [], by simpa using hout, by simp⟩
  · intro j σ' _ _ hI
    obtain ⟨h2, h1, hloc, hst, -⟩ := hI
    exact ⟨h2, Expr.safe ⟨hloc, hst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hst.2]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h2, h1, hloc, hst, hsm, h13', h12', Oa, hOa, hOam⟩ := hI
    have hPB : PB c.B σ' := ⟨hloc, hst.1⟩
    have h67 := hdp.2.2.2 (⟨j, hj⟩ : Fin c.n)
    have hv6 : (rdE 6 (V 2)).val σ' = layv G c.kk F ci A u (⟨j, hj⟩ : Fin c.n) := by
      rw [val_rdE hst.2 6 (V 2) j (by simp [h2]), arr_eq_ar,
        dfs_same_ar hsm (by norm_num) (by simp)]
      exact h67.1
    have hv7 : (rdE 7 (V 2)).val σ' = if surv G c.kk F ci A u (⟨j, hj⟩ : Fin c.n) then 1 else 0 := by
      rw [val_rdE hst.2 7 (V 2) j (by simp [h2]), arr_eq_ar,
        dfs_same_ar hsm (by norm_num) (by simp)]
      exact h67.2
    -- the skip case
    have hskip : ¬ p (⟨j, hj⟩ : Fin c.n) → Ends c.lim (prog c.kk) d Stmt.skip σ' (60 + dfsGen p (dfsCost c G F A u ci) j - 17 - 17)
        (fun σ'' => σ''.loc 2 = j ∧ I (j + 1) { σ'' with loc := Function.update σ''.loc 2 ((j : ℤ) + 1) }) := by
      intro hnp
      refine Ends.skip' ⟨h2, by simp, by simp [h1],
        locs_update hloc 2 (by positivity) (by push_cast; omega), hst, hsm, h13', h12', Oa, hOa, ?_⟩
      rw [Finset.sum_range_succ, dfsGen_neg p _ hj hnp, add_zero]
      exact hOam
    refine Ends.ite' (60 + dfsGen p (dfsCost c G F A u ci) j - 17)
      (Cond.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega))
    · intro hc6
      simp only [Cond.Holds, hv6, val_C] at hc6
      have hl1 : layv G c.kk F ci A u (⟨j, hj⟩ : Fin c.n) = 1 := by exact_mod_cast hc6
      refine Ends.ite' (60 + dfsGen p (dfsCost c G F A u ci) j - 17 - 17)
        (Cond.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega))
      · intro hc7
        simp only [Cond.Holds, hv7, val_C] at hc7
        have hsv : surv G c.kk F ci A u (⟨j, hj⟩ : Fin c.n) := by
          by_contra hns; rw [if_neg hns] at hc7; norm_num at hc7
        have hpx : p (⟨j, hj⟩ : Fin c.n) := ⟨hl1, hsv⟩
        have hOalen : Oa.length = ∑ l ∈ Finset.range j,
            dfsGen p (fun x => (emDfs G c.kk F ci A u [] x).card) l := by
          rw [← Multiset.coe_card, hOam, Multiset.card_sum]
          apply Finset.sum_congr rfl; intro l _
          unfold dfsGen; split_ifs <;> rfl
        have hpart : ∑ l ∈ Finset.range (j + 1),
            dfsGen p (fun x => (emDfs G c.kk F ci A u [] x).card) l ≤ (emCol G c.kk F ci A u).card := by
          rw [hcolcard]
          exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
        rw [Finset.sum_range_succ, dfsGen_pos p _ hj hpx] at hpart
        refine SpecP.call (hdfs (O ++ Oa) [] (⟨j, hj⟩ : Fin c.n)) (p := pDfs) rfl (by omega) (by omega) ?_ ?_ ?_
          hst ?_ ?_ ?_
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
          · simp [V]
          · simp [V]
        · simp [h1, h2]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, List.length_nil]
          rintro a (rfl | rfl | rfl)
          · constructor <;> push_cast <;> omega
          · constructor <;> push_cast <;> omega
          · constructor <;> omega
        · refine ⟨dfs_pre_transfer c G F A u ci hdp hsm (by rw [h12', hp0]), hOa,
            dfs_room_mono c hroom (by simp only [List.length_append]; omega), by rw [h12', hp0],
            fun i h => absurd h (Nat.not_lt_zero _), by simpa using hl1, hsv,
            fun i h => absurd h (Nat.not_lt_zero _), by simp⟩
        · intro m'' r hstd'' hr0 hrB hpost
          obtain ⟨hs'', h13'', h12'', Oc, hOc, hOcm⟩ := hpost
          refine ⟨by simp [h2], by simp, by simp [h1],
            locs_update (locs_update hloc 0 hr0 hrB) 2 (by positivity) (by push_cast; omega),
            hstd'', hsm.trans hs'', fun i hi => (h13'' i hi).trans (h13' i hi),
            (h12'' 0 (by simp)).trans h12', Oa ++ Oc, by simpa using hOc, ?_⟩
          rw [← Multiset.coe_add, hOam, hOcm, Finset.sum_range_succ, dfsGen_pos p _ hj hpx]
        · have := dfsGen_pos p (dfsCost c G F A u ci) hj hpx
          rw [this]
          (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega)
      · intro hc7
        simp only [Cond.Holds, hv7, val_C] at hc7
        have hns : ¬ surv G c.kk F ci A u (⟨j, hj⟩ : Fin c.n) := by
          intro hs; rw [if_pos hs] at hc7; exact hc7 rfl
        exact hskip (fun h => hns h.2)
    · intro hc6
      simp only [Cond.Holds, hv6, val_C] at hc6
      exact Ends.mono' (hskip (fun h => hc6 (by exact_mod_cast h.1))) (by omega) (fun _ h => h)
  · intro σ' hI
    obtain ⟨-, -, hloc, hst, hsm, h13', h12', Oa, hOa, hOam⟩ := hI
    refine ⟨hst, (hloc 0).1, (hloc 0).2, hsm, h13', h12', Oa, hOa, ?_⟩
    rw [hOam, hcol]
    exact dfsGen_sum p _
  · rw [← Finset.range_eq_Ico]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [dfsGen_sum p (dfsCost c G F A u ci)]
    have hfe : ∑ x ∈ Finset.univ.filter p, dfsCost c G F A u ci x = ∑ x ∈ Finset.univ.filter
        (fun x : Fin c.n => layv G c.kk F ci A u x = 1 ∧ surv G c.kk F ci A u x),
        dfsCost c G F A u ci x :=
      Finset.sum_congr (by ext y; simp [p]) (fun _ _ => rfl)
    rw [hfe]
    have hKv : K = 10000 := rfl
    rw [hKv]
    (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega)

end ECL


