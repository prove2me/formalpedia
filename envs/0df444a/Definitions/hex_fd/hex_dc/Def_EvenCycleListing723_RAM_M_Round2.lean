-- Prove2me | Definitions.hex_fd.hex_dc.Def_EvenCycleListing723_RAM_M_Round2
-- name    : EvenCycleListing723_RAM_M_Round2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:50:19.245792+00:00
-- url     : https://prove2.me/theorems/fddc1bcd-137a-5e70-a590-d7f1544005cb
-- title:
--   One round lists each cycle through the root exactly once
-- statement:
--   Full layered paths are the forward-colored cycles through the root inside the alive set; with a perfect family, the rows together emit each such cycle exactly once; counting facts for the cost.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_6d.hex_a4.Def_EvenCycleListing723_RAM_MathSpec
import Definitions.hex_f2.hex_7e.Def_EvenCycleListing723_RAM_M_Round1

set_option autoImplicit false

/-!
# The global statements `T_count`, `T_correct`, `T_round`, `T_paths`
-/

namespace ECL
open EvenCycleListing723.Main M

section global
variable {n : ℕ}

theorem rnd_mem_listsLen {m : ℕ} (xs : List (Fin n)) : xs ∈ listsLen n m ↔ xs.length = m := by
  unfold listsLen
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨fun i => xs[i], List.ofFn_getElem⟩

theorem rnd_card_listsLen (m : ℕ) : (listsLen n m).card ≤ n ^ m := by
  unfold listsLen
  refine Finset.card_image_le.trans ?_
  simp

theorem rnd_mem_cycAll (G : SimpleGraph (Fin n)) (kk : ℕ) (xs : List (Fin n)) :
    xs ∈ cycAll G kk ↔ cycleSequence G kk xs ∧ canonical xs = xs := by
  classical
  unfold cycAll
  rw [Finset.mem_filter, rnd_mem_listsLen]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.1.1, h⟩

theorem rnd_cycAll_inj (G : SimpleGraph (Fin n)) {kk : ℕ} (hk : 2 ≤ kk) :
    Set.InjOn sequenceEdges (cycAll G kk : Set (List (Fin n))) := by
  intro xs hx ys hy he
  rw [Finset.mem_coe, rnd_mem_cycAll] at hx hy
  exact rnd_seqEdges_inj G hk hx.1 hy.1 hx.2 hy.2 he

theorem rnd_cycAll_image (G : SimpleGraph (Fin n)) {kk : ℕ} (hk : 2 ≤ kk) :
    (cycAll G kk).image sequenceEdges = cycleCopies G kk := by
  ext E
  rw [Finset.mem_image]
  constructor
  · rintro ⟨xs, hx, rfl⟩
    rw [rnd_mem_cycAll] at hx
    exact rnd_seqEdges_mem_copies G hk hx.1
  · intro hE
    obtain ⟨xs, hxs, rfl⟩ := rnd_copies_surj G hE
    obtain ⟨h1, h2, h3⟩ := rnd_cs_canonical G (by omega) hxs
    exact ⟨canonical xs, (rnd_mem_cycAll G kk _).2 ⟨h1, h2⟩, h3⟩

theorem T_count_ok (G : SimpleGraph (Fin n)) (kk : ℕ) : T_count G kk := by
  intro hk
  have hc : (cycAll G kk).card = cycleCount G kk := by
    rw [cycleCount, ← rnd_cycAll_image G hk, Finset.card_image_of_injOn (rnd_cycAll_inj G hk)]
  refine ⟨hc, ?_⟩
  rw [← hc]
  refine le_trans ?_ (rnd_card_listsLen (n := n) (2 * kk))
  classical
  unfold cycAll
  exact Finset.card_filter_le _ _

theorem T_correct_ok (G : SimpleGraph (Fin n)) (kk : ℕ) : T_correct G kk := by
  intro hk O hO
  have hmem : ∀ xs, xs ∈ O ↔ xs ∈ cycAll G kk := by
    intro xs
    rw [← Multiset.mem_coe, hO, Finset.mem_val]
  have hnd : O.Nodup := by
    have := (cycAll G kk).nodup
    rw [← hO] at this
    exact Multiset.coe_nodup.1 this
  refine ⟨fun xs hx => (rnd_mem_cycAll G kk xs).1 ((hmem xs).1 hx), ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hnd
    intro xs hx ys hy he
    exact rnd_cycAll_inj G hk ((hmem xs).1 hx) ((hmem ys).1 hy) he
  · rw [← rnd_cycAll_image G hk]
    ext E
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, hmem]


/-! ## Balls -/

theorem rnd_ball_sub_A (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) :
    ∀ (r : ℕ) (v : Fin n), v ∈ ball G A u r → v ∈ A := by
  classical
  intro r
  induction r with
  | zero =>
    intro v hv
    simp only [ball] at hv
    split_ifs at hv with h
    · rw [Finset.mem_singleton] at hv; rw [hv]; exact h
    · simp at hv
  | succ r ih =>
    intro v hv
    simp only [ball] at hv
    rcases Finset.mem_union.1 hv with h | h
    · exact ih v h
    · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 h
      unfold neighbors at hw
      exact (Finset.mem_filter.1 hw).1

theorem rnd_ball_succ (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) (r : ℕ) :
    ball G A u r ⊆ ball G A u (r + 1) := by
  intro v hv
  simp only [ball]
  exact Finset.mem_union_left _ hv

theorem rnd_ball_mono (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) {r r' : ℕ}
    (h : r ≤ r') : ball G A u r ⊆ ball G A u r' := by
  induction r', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (rnd_ball_succ G A u m)

theorem rnd_ball_step (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) {r : ℕ}
    {v w : Fin n} (hv : v ∈ ball G A u r) (hw : w ∈ A) (hvw : G.Adj v w) : w ∈ ball G A u (r + 1) := by
  classical
  simp only [ball]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, ?_⟩)
  unfold neighbors
  exact Finset.mem_filter.2 ⟨hw, hvw⟩

theorem rnd_ball_zero (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) (hu : u ∈ A) :
    u ∈ ball G A u 0 := by
  simp [ball, hu]

theorem rnd_path_ball (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) (hu : u ∈ A)
    (l : List (Fin n)) (hA : ∀ v ∈ l, v ∈ A) (h0 : ∀ h : 0 < l.length, G.Adj u l[0])
    (hs : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i + 1]) :
    ∀ i (h : i < l.length), l[i] ∈ ball G A u (i + 1) := by
  intro i
  induction i with
  | zero =>
    intro h
    exact rnd_ball_step G A u (rnd_ball_zero G A u hu) (hA _ (List.getElem_mem _)) (h0 h)
  | succ i ih =>
    intro h
    exact rnd_ball_step G A u (ih (by omega)) (hA _ (List.getElem_mem _)) (hs i h)

/-! ## Layer values -/

section layer
variable (G : SimpleGraph (Fin n)) (kk : ℕ) (F : ℕ → ℕ → ℕ) (ci : ℕ) (A : Finset (Fin n)) (u : Fin n)

theorem rnd_layv_pos {y : Fin n} {j : ℕ} (h : layv G kk F ci A u y = j + 1) :
    y ∈ ball G A u kk ∧ y ≠ u ∧ F ci y.val = j ∧
      ((F ci y.val = 0 ∨ F ci y.val = sC kk - 1) → G.Adj u y) := by
  unfold layv at h
  by_cases h1 : y ∈ ball G A u kk ∧ y ≠ u
  · rw [if_pos h1] at h
    by_cases h2 : (F ci y.val = 0 ∨ F ci y.val = sC kk - 1) ∧ ¬ G.Adj u y
    · rw [if_pos h2] at h; omega
    · rw [if_neg h2] at h
      refine ⟨h1.1, h1.2, by omega, fun h3 => ?_⟩
      by_contra h4
      exact h2 ⟨h3, h4⟩
  · rw [if_neg h1] at h; omega

theorem rnd_layv_eq {y : Fin n} (h1 : y ∈ ball G A u kk) (h2 : y ≠ u)
    (h3 : (F ci y.val = 0 ∨ F ci y.val = sC kk - 1) → G.Adj u y) :
    layv G kk F ci A u y = F ci y.val + 1 := by
  unfold layv
  rw [if_pos ⟨h1, h2⟩, if_neg]
  rintro ⟨h4, h5⟩
  exact h5 (h3 h4)

/-- Forward colorfulness. -/
def rnd_fwd (c : ℕ) (q : List (Fin n)) : Prop := ∀ i (h : i < q.length), F c (q[i]).val = i

theorem rnd_fwd_reverse (c : ℕ) (q : List (Fin n)) :
    rnd_fwd F c q.reverse ↔ ∀ i (h : i < q.length), F c (q[i]).val + i + 1 = q.length := by
  constructor
  · intro h i hi
    have := h (q.length - 1 - i) (by simp; omega)
    simp only [List.getElem_reverse] at this
    have e : q.length - 1 - (q.length - 1 - i) = i := by omega
    simp only [e] at this
    omega
  · intro h i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have := h (q.length - 1 - i) (by omega)
    omega

theorem rnd_colorful_iff (c : ℕ) (q : List (Fin n)) :
    colorful F c q ↔ rnd_fwd F c q ∨ rnd_fwd F c q.reverse := by
  rw [rnd_fwd_reverse]; rfl

theorem rnd_colorful_reverse (c : ℕ) (q : List (Fin n)) :
    colorful F c q.reverse ↔ colorful F c q := by
  rw [rnd_colorful_iff, rnd_colorful_iff, List.reverse_reverse, or_comm]

theorem rnd_isFirst_reverse (q : List (Fin n)) : isFirst F ci q.reverse ↔ isFirst F ci q := by
  unfold isFirst
  simp only [rnd_colorful_reverse]

theorem rnd_fwd_not_both (hk : 2 ≤ kk) (c : ℕ) (q : List (Fin n)) (hl : q.length = sC kk)
    (h1 : rnd_fwd F c q) (h2 : rnd_fwd F c q.reverse) : False := by
  rw [rnd_fwd_reverse] at h2
  have hs : 3 ≤ sC kk := by unfold sC; omega
  have a := h1 0 (by omega)
  have b := h2 0 (by omega)
  omega

/-- Full paths: the root-closed sequence is a cycle in `A`, colored forward. -/
theorem rnd_full_imp (hk : 2 ≤ kk) (hu : u ∈ A) (q : List (Fin n)) (hl : q.length = sC kk)
    (hq : IsFull G kk F ci A u q) :
    cycleSequence G kk (u :: q) ∧ (∀ v ∈ u :: q, v ∈ A) ∧ rnd_fwd F ci q := by
  have hs : 3 ≤ sC kk := by unfold sC; omega
  have hsk : sC kk + 1 = 2 * kk := by unfold sC; omega
  obtain ⟨x, hx, hx1, -, -, -, hch⟩ := hq
  have hq0 : q[0]'(by omega) = x := by
    cases q with
    | nil => simp at hl; omega
    | cons a t => simp at hx; simp [hx]
  rw [List.isChain_iff_getElem] at hch
  have hlay : ∀ i (h : i < q.length), layv G kk F ci A u q[i] = i + 1 := by
    intro i
    induction i with
    | zero => intro h; rw [hq0, hx1]
    | succ i ih =>
      intro h
      rw [(hch i h).2.2.2.2.2, ih (by omega)]
  have hpos : ∀ i (h : i < q.length), _ := fun i h => rnd_layv_pos G kk F ci A u (hlay i h)
  have hfwd : rnd_fwd F ci q := fun i h => (hpos i h).2.2.1
  refine ⟨?_, ?_, hfwd⟩
  · apply rnd_cycleSequence_of_adj G kk (by simp only [List.length_cons]; omega)
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hm
        obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hm
        exact (hpos i hi).2.1 hiu
      · rw [List.nodup_iff_injective_getElem]
        intro i j hij
        have := congrArg (fun v : Fin n => F ci v.val) hij
        simp only [hfwd i.1 i.2, hfwd j.1 j.2] at this
        exact Fin.ext this
    · intro i hi
      simp only [List.length_cons] at hi ⊢
      rcases Nat.lt_or_ge (i + 1) (q.length + 1) with h | h
      · have e : (i + 1) % (q.length + 1) = i + 1 := Nat.mod_eq_of_lt h
        simp only [e]
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact (hpos 0 (by omega)).2.2.2 (Or.inl (hfwd 0 _))
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact (hch i (by omega)).2.2.2.1
      · have hi' : i = q.length := by omega
        subst hi'
        have e : (q.length + 1) % (q.length + 1) = 0 := Nat.mod_self _
        simp only [e]
        have hq1 : (u :: q)[q.length]'(by simp) = q[q.length - 1]'(by omega) := by
          rw [List.getElem_cons]
          rw [dif_neg (by omega)]
        simp only [List.getElem_cons_zero, hq1]
        refine G.adj_symm ((hpos (q.length - 1) (by omega)).2.2.2 (Or.inr ?_))
        rw [hfwd]; omega
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hu
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact rnd_ball_sub_A G A u kk _ (hpos i hi).1


theorem rnd_cs_root_adj (q : List (Fin n)) (hcs : cycleSequence G kk (u :: q)) :
    q.length + 1 = 2 * kk ∧ (∀ h : 0 < q.length, G.Adj u q[0]) ∧
      (∀ i (h : i + 1 < q.length), G.Adj q[i] q[i + 1]) ∧
      (∀ h : 0 < q.length, G.Adj q[q.length - 1] u) := by
  have hl : q.length + 1 = 2 * kk := by have := hcs.1; simpa using this
  have hadj := rnd_cycleSequence_adj G kk hcs
  refine ⟨hl, fun h => ?_, fun i h => ?_, fun h => ?_⟩
  · have := hadj 0 (by simp)
    have e : (0 + 1) % (u :: q).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
    simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at this
    exact this
  · have := hadj (i + 1) (by simp; omega)
    have e : (i + 1 + 1) % (u :: q).length = i + 1 + 1 := Nat.mod_eq_of_lt (by simp; omega)
    simp only [e, List.getElem_cons_succ] at this
    exact this
  · have := hadj q.length (by simp)
    have e : (q.length + 1) % (u :: q).length = 0 := by simp
    have hq1 : (u :: q)[q.length]'(by simp) = q[q.length - 1]'(by omega) := by
      rw [List.getElem_cons, dif_neg (by omega)]
    simp only [e, List.getElem_cons_zero, hq1] at this
    exact this

/-- Conversely, a forward-colored cycle through the root in `A` is a full path. -/
theorem rnd_full_of (hk : 2 ≤ kk) (hu : u ∈ A) (q : List (Fin n)) (hl : q.length = sC kk)
    (hcs : cycleSequence G kk (u :: q)) (hA : ∀ v ∈ u :: q, v ∈ A) (hf : rnd_fwd F ci q) :
    IsFull G kk F ci A u q := by
  have hs : 3 ≤ sC kk := by unfold sC; omega
  have hsk : sC kk + 1 = 2 * kk := by unfold sC; omega
  obtain ⟨-, h0, hs1, hlast⟩ := rnd_cs_root_adj G kk u q hcs
  have hqA : ∀ v ∈ q, v ∈ A := fun v hv => hA v (List.mem_cons_of_mem _ hv)
  have hb1 := rnd_path_ball G A u hu q hqA h0 hs1
  have hb2 := rnd_path_ball G A u hu q.reverse (fun v hv => hqA v (List.mem_reverse.1 hv))
    (fun h => by
      simp only [List.getElem_reverse, List.length_reverse] at h ⊢
      have := hlast (by omega)
      simpa using G.adj_symm this)
    (fun i h => by
      simp only [List.length_reverse] at h
      simp only [List.getElem_reverse]
      have := hs1 (q.length - 1 - (i + 1)) (by omega)
      have e : q.length - 1 - (i + 1) + 1 = q.length - 1 - i := by omega
      simp only [e] at this
      exact G.adj_symm this)
  have hb : ∀ j (h : j < q.length), q[j] ∈ ball G A u (j + 1) ∧
      q[j] ∈ ball G A u (q.length - j) := by
    intro j h
    refine ⟨hb1 j h, ?_⟩
    have := hb2 (q.length - 1 - j) (by simp; omega)
    simp only [List.getElem_reverse] at this
    have e : q.length - 1 - (q.length - 1 - j) = j := by omega
    simp only [e] at this
    have e2 : q.length - 1 - j + 1 = q.length - j := by omega
    rw [e2] at this
    exact this
  have hkk : ∀ j (h : j < q.length), q[j] ∈ ball G A u kk := by
    intro j h
    by_cases hj : j + 1 ≤ kk
    · exact rnd_ball_mono G A u hj (hb j h).1
    · exact rnd_ball_mono G A u (by omega) (hb j h).2
  have hnu : ∀ j (h : j < q.length), q[j] ≠ u := by
    intro j h he
    have hnd := hcs.2.1
    rw [List.nodup_cons] at hnd
    exact hnd.1 (he ▸ List.getElem_mem _)
  have hlay : ∀ j (h : j < q.length), layv G kk F ci A u q[j] = j + 1 := by
    intro j h
    rw [rnd_layv_eq G kk F ci A u (hkk j h) (hnu j h), hf j h]
    rw [hf j h]
    rintro (h1 | h1)
    · subst h1; exact h0 h
    · have e : j = q.length - 1 := by omega
      subst e
      exact G.adj_symm (hlast (by omega))
  have hch : List.IsChain (ledge G kk F ci A u) q := by
    rw [List.isChain_iff_getElem]
    intro i h
    refine ⟨hkk i (by omega), hkk (i + 1) h, ?_, hs1 i h, by rw [hlay i (by omega)]; omega, ?_⟩
    · by_cases hi : i + 1 ≤ kk - 1
      · exact Or.inl (rnd_ball_mono G A u hi (hb i (by omega)).1)
      · exact Or.inr (rnd_ball_mono G A u (by omega) (hb (i + 1) h).2)
    · rw [hlay i (by omega), hlay (i + 1) h]
  have hhead : q.head? = some (q[0]'(by omega)) := by
    cases q with
    | nil => simp at hl; omega
    | cons a t => rfl
  have hl0 := hlay 0 (by omega)
  exact ⟨q[0]'(by omega), hhead, hl0, q[0]'(by omega), hhead, by rw [hl0, hl], hch⟩

end layer

/-! ## Orientations through the root -/

theorem rnd_rotate_head (l : List (Fin n)) (hl : l.Nodup) (j p : ℕ) (hp : p < l.length)
    (t : List (Fin n)) (h : l.rotate j = l[p] :: t) : l.rotate j = l.rotate p := by
  have hpos : 0 < l.length := by omega
  have h0 : (l.rotate j)[0]'(by simp; omega) = l[(0 + j) % l.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate _ _ _ _
  have h1 : (l.rotate j)[0]'(by simp; omega) = l[p] := by simp only [h, List.getElem_cons_zero]
  rw [h1] at h0
  have := (hl.getElem_inj_iff).1 h0
  rw [← List.rotate_mod l j, Nat.zero_add] at *
  rw [← this]

theorem rnd_root_orient (u : Fin n) (q1 q2 : List (Fin n)) (hn : (u :: q1).Nodup)
    (hD : rnd_Dih (u :: q1) (u :: q2)) : q2 = q1 ∨ q2 = q1.reverse := by
  rcases hD with ⟨j, hj⟩ | ⟨j, hj⟩
  · left
    have := rnd_rotate_head (u :: q1) hn j 0 (by simp) q2 hj
    rw [List.rotate_zero, hj] at this
    exact (List.cons.inj this).2
  · right
    rw [List.reverse_cons] at hj
    have hn' : (q1.reverse ++ [u]).Nodup := by
      rw [← List.reverse_cons]; exact List.nodup_reverse.2 hn
    have hp : (q1.reverse ++ [u])[q1.reverse.length]'(by simp) = u := by
      simp
    have := rnd_rotate_head (q1.reverse ++ [u]) hn' j q1.reverse.length (by simp) q2
      (by rw [hp]; exact hj)
    rw [List.rotate_append_length_eq, hj] at this
    exact (List.cons.inj this).2

theorem rnd_exists_root {u : Fin n} {xs : List (Fin n)} (hu : u ∈ xs) :
    ∃ q, rnd_Dih xs (u :: q) := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hu
  cases h : xs.rotate p with
  | nil =>
    exfalso
    have := congrArg List.length h
    rw [List.length_rotate, List.length_nil] at this; omega
  | cons a t =>
    have h0 : (xs.rotate p)[0]'(by simp; omega) = xs[(0 + p) % xs.length]'(Nat.mod_lt _ (by omega)) :=
      List.getElem_rotate _ _ _ _
    simp only [h, List.getElem_cons_zero, Nat.zero_add, Nat.mod_eq_of_lt hp] at h0
    refine ⟨t, ?_⟩
    rw [← h0, ← h]
    exact rnd_Dih_rotate xs p

theorem rnd_Dih_root_rev (u : Fin n) (q : List (Fin n)) : rnd_Dih (u :: q) (u :: q.reverse) := by
  right
  refine ⟨q.reverse.length, ?_⟩
  rw [List.reverse_cons, List.rotate_append_length_eq]
  rfl


/-! ## Membership in the round's finsets -/

section mem
variable (G : SimpleGraph (Fin n)) (kk : ℕ) (F : ℕ → ℕ → ℕ) (ci : ℕ) (A : Finset (Fin n)) (u : Fin n)

theorem rnd_mem_fullPaths (q : List (Fin n)) :
    q ∈ fullPaths G kk F ci A u ↔ q.length = sC kk ∧ IsFull G kk F ci A u q := by
  classical
  unfold fullPaths
  rw [Finset.mem_filter, rnd_mem_listsLen]

theorem rnd_mem_emCol (xs : List (Fin n)) :
    xs ∈ emCol G kk F ci A u ↔ ∃ q, (q.length = sC kk ∧ IsFull G kk F ci A u q) ∧
      isFirst F ci q ∧ canonical (u :: q) = xs := by
  classical
  unfold emCol
  simp only [Finset.mem_image, Finset.mem_filter, rnd_mem_fullPaths, and_assoc]

theorem rnd_mem_compsFrom (x : Fin n) (q : List (Fin n)) :
    q ∈ compsFrom G kk F ci A u x ↔ q.length = sC kk + 1 - layv G kk F ci A u x ∧
      q.head? = some x ∧ List.IsChain (ledge G kk F ci A u) q := by
  classical
  unfold compsFrom
  rw [Finset.mem_filter, rnd_mem_listsLen]

theorem rnd_mem_cycR (xs : List (Fin n)) :
    xs ∈ cycR G kk A u ↔ (cycleSequence G kk xs ∧ canonical xs = xs) ∧ u ∈ xs ∧ ∀ v ∈ xs, v ∈ A := by
  classical
  unfold cycR
  rw [Finset.mem_filter, rnd_mem_cycAll]

theorem rnd_full_canon_mem (hk : 2 ≤ kk) (hu : u ∈ A) (q : List (Fin n)) (hl : q.length = sC kk)
    (hq : IsFull G kk F ci A u q) : canonical (u :: q) ∈ cycR G kk A u := by
  obtain ⟨hcs, hA, -⟩ := rnd_full_imp G kk F ci A u hk hu q hl hq
  obtain ⟨h1, h2, -⟩ := rnd_cs_canonical G (by omega) hcs
  have hD := (rnd_canonical_spec (List.cons_ne_nil u q)).1
  rw [rnd_mem_cycR]
  refine ⟨⟨h1, h2⟩, (rnd_Dih_mem hD u).1 List.mem_cons_self, fun v hv => hA v ((rnd_Dih_mem hD v).2 hv)⟩

theorem rnd_emCol_sub (hk : 2 ≤ kk) (hu : u ∈ A) (xs : List (Fin n))
    (hx : xs ∈ emCol G kk F ci A u) : xs ∈ cycR G kk A u := by
  obtain ⟨q, ⟨hl, hq⟩, -, rfl⟩ := (rnd_mem_emCol G kk F ci A u xs).1 hx
  exact rnd_full_canon_mem G kk F ci A u hk hu q hl hq

/-- A cycle through the root is emitted in row `ci` iff `ci` is the first row coloring it. -/
theorem rnd_emCol_iff (hk : 2 ≤ kk) (hu : u ∈ A) (xs : List (Fin n)) (hx : xs ∈ cycR G kk A u)
    (q0 : List (Fin n)) (hD : rnd_Dih xs (u :: q0)) :
    xs ∈ emCol G kk F ci A u ↔ colorful F ci q0 ∧ isFirst F ci q0 := by
  rw [rnd_mem_cycR] at hx
  obtain ⟨⟨hcs, hcan⟩, -, hxA⟩ := hx
  have hcs0 := rnd_cycleSequence_Dih G kk hD hcs
  have hA0 : ∀ v ∈ u :: q0, v ∈ A := fun v hv => hxA v ((rnd_Dih_mem hD v).2 hv)
  have hl0 : q0.length = sC kk := by
    have := hcs0.1; simp only [List.length_cons] at this; unfold sC; omega
  have hxne : xs ≠ [] := rnd_ne_nil_of_cs G (by omega) hcs
  rw [rnd_mem_emCol]
  constructor
  · rintro ⟨q, ⟨hl, hq⟩, hfirst, hc⟩
    have hD1 : rnd_Dih (u :: q) xs := by
      rw [← hc]; exact (rnd_canonical_spec (List.cons_ne_nil u q)).1
    have hD2 : rnd_Dih (u :: q0) (u :: q) := rnd_Dih_trans (rnd_Dih_symm hD) (rnd_Dih_symm hD1)
    have hfwd := (rnd_full_imp G kk F ci A u hk hu q hl hq).2.2
    have hcol : colorful F ci q := (rnd_colorful_iff F ci q).2 (Or.inl hfwd)
    rcases rnd_root_orient u q0 q hcs0.2.1 hD2 with rfl | rfl
    · exact ⟨hcol, hfirst⟩
    · exact ⟨(rnd_colorful_reverse F ci q0).1 hcol, (rnd_isFirst_reverse F ci q0).1 hfirst⟩
  · rintro ⟨hcol, hfirst⟩
    rcases (rnd_colorful_iff F ci q0).1 hcol with hf | hf
    · refine ⟨q0, ⟨hl0, rnd_full_of G kk F ci A u hk hu q0 hl0 hcs0 hA0 hf⟩, hfirst, ?_⟩
      rw [← rnd_canonical_eq hxne hD, hcan]
    · have hDr : rnd_Dih xs (u :: q0.reverse) := rnd_Dih_trans hD (rnd_Dih_root_rev u q0)
      have hcsr := rnd_cycleSequence_Dih G kk hDr hcs
      have hAr : ∀ v ∈ u :: q0.reverse, v ∈ A := fun v hv => hxA v ((rnd_Dih_mem hDr v).2 hv)
      have hlr : q0.reverse.length = sC kk := by rw [List.length_reverse, hl0]
      refine ⟨q0.reverse, ⟨hlr, rnd_full_of G kk F ci A u hk hu _ hlr hcsr hAr hf⟩,
        (rnd_isFirst_reverse F ci q0).2 hfirst, ?_⟩
      rw [← rnd_canonical_eq hxne hDr, hcan]

theorem rnd_Sv_of_chain : ∀ (r : List (Fin n)) (x : Fin n),
    List.IsChain (ledge G kk F ci A u) (x :: r) → layv G kk F ci A u x + r.length = sC kk →
      Sv G kk F ci A u r.length x := by
  intro r
  induction r with
  | nil =>
    intro x _ h
    show layv G kk F ci A u x = sC kk
    simpa using h
  | cons y t ih =>
    intro x hc h
    rw [List.isChain_cons_cons] at hc
    have hxy := hc.1
    have hy : layv G kk F ci A u y + t.length = sC kk := by
      rw [hxy.2.2.2.2.2]; simp only [List.length_cons] at h; omega
    have ih' := ih y hc.2 hy
    simp only [List.length_cons]
    exact ⟨by simp only [List.length_cons] at h; omega, hxy.2.2.2.2.1, y, hxy, ih'⟩

end mem

/-! ## The main statements -/

theorem T_round_ok (G : SimpleGraph (Fin n)) (kk : ℕ) : T_round G kk := by
  classical
  intro NF F hk _ hP A u hu
  refine Multiset.ext.2 (fun xs => ?_)
  rw [Multiset.count_sum', Multiset.count_eq_of_nodup (cycR G kk A u).nodup]
  have hterm : ∀ ci, Multiset.count xs (emCol G kk F ci A u).val =
      if xs ∈ emCol G kk F ci A u then 1 else 0 := fun ci =>
    by rw [Multiset.count_eq_of_nodup (emCol G kk F ci A u).nodup]; rfl
  by_cases hx : xs ∈ cycR G kk A u
  · rw [if_pos (Finset.mem_val.mpr hx)]
    have hx' := hx
    rw [rnd_mem_cycR] at hx'
    obtain ⟨⟨hcs, -⟩, hux, -⟩ := hx'
    obtain ⟨q0, hD⟩ := rnd_exists_root hux
    have hcs0 := rnd_cycleSequence_Dih G kk hD hcs
    have hl0 : q0.length = sC kk := by
      have := hcs0.1; simp only [List.length_cons] at this; unfold sC; omega
    have hnd0 : q0.Nodup := (List.nodup_cons.1 hcs0.2.1).2
    obtain ⟨c, hcNF, hcf⟩ := hP q0 hl0 hnd0
    have hex : ∃ c, colorful F c q0 := ⟨c, Or.inl hcf⟩
    have hc0 : ∀ ci, (colorful F ci q0 ∧ isFirst F ci q0) ↔ ci = Nat.find hex := by
      intro ci
      rw [eq_comm, Nat.find_eq_iff]
      rfl
    have hle : Nat.find hex < NF := lt_of_le_of_lt (Nat.find_min' hex (Or.inl hcf)) hcNF
    have hterm' : ∀ ci, Multiset.count xs (emCol G kk F ci A u).val =
        if ci = Nat.find hex then 1 else 0 := by
      intro ci
      rw [hterm ci]
      have key := rnd_emCol_iff G kk F ci A u hk hu xs hx q0 hD
      by_cases h : ci = Nat.find hex
      · rw [if_pos (key.2 ((hc0 ci).2 h)), if_pos h]
      · rw [if_neg (fun h' => h ((hc0 ci).1 (key.1 h'))), if_neg h]
    rw [Finset.sum_congr rfl (fun ci _ => hterm' ci), Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 hle)]
  · rw [if_neg (fun h => hx (Finset.mem_val.mp h))]
    apply Finset.sum_eq_zero
    intro ci _
    rw [hterm ci, if_neg (fun h => hx (rnd_emCol_sub G kk F ci A u hk hu xs h))]

theorem T_paths_ok (G : SimpleGraph (Fin n)) (kk : ℕ) : T_paths G kk := by
  classical
  intro F ci A u hk _ hu
  have hs : 3 ≤ sC kk := by unfold sC; omega
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.card_le_card_of_injOn (fun q => canonical (u :: q))
    · intro q hq
      rw [Finset.mem_coe, rnd_mem_fullPaths] at hq
      exact rnd_full_canon_mem G kk F ci A u hk hu q hq.1 hq.2
    · intro q1 hq1 q2 hq2 he
      rw [Finset.mem_coe, rnd_mem_fullPaths] at hq1 hq2
      have hD := rnd_Dih_of_canonical_eq (List.cons_ne_nil u q1) (List.cons_ne_nil u q2) he
      obtain ⟨hcs1, -, hf1⟩ := rnd_full_imp G kk F ci A u hk hu q1 hq1.1 hq1.2
      obtain ⟨-, -, hf2⟩ := rnd_full_imp G kk F ci A u hk hu q2 hq2.1 hq2.2
      rcases rnd_root_orient u q1 q2 hcs1.2.1 hD with h | h
      · exact h.symm
      · exfalso
        rw [h] at hf2
        exact rnd_fwd_not_both kk F hk ci q1 hq1.1 hf1 hf2
  · unfold emCol
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · rw [← Finset.card_biUnion]
    · congr 1
      ext q
      rw [Finset.mem_biUnion, rnd_mem_fullPaths]
      constructor
      · rintro ⟨x, hx, hq⟩
        rw [Finset.mem_filter] at hx
        rw [rnd_mem_compsFrom] at hq
        obtain ⟨hl, hh, hc⟩ := hq
        rw [hx.2.1] at hl
        have hl' : q.length = sC kk := by omega
        exact ⟨hl', x, hh, hx.2.1, x, hh, by rw [hx.2.1, hl'], hc⟩
      · rintro ⟨hl, x, hh, hx1, -, -, -, hc⟩
        refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1, ?_⟩,
          (rnd_mem_compsFrom G kk F ci A u x q).2 ⟨by rw [hx1, hl]; omega, hh, hc⟩⟩
        cases q with
        | nil => simp at hh
        | cons y r =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          refine ⟨r.length, rnd_Sv_of_chain G kk F ci A u r y hc ?_⟩
          simp only [List.length_cons] at hl
          omega
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro q hqx hqy
      rw [rnd_mem_compsFrom] at hqx hqy
      rw [hqx.2.1] at hqy
      exact hxy (Option.some.inj hqy.2.1)

end global
end ECL


