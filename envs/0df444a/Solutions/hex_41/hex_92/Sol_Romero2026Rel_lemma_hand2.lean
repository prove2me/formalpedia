-- Prove2me | solution 1 for Romero2026Rel.lemma_hand2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:26:41.893786+00:00
-- url     : https://prove2.me/submissions/8775c27f-98d2-4c9a-8d26-bd58cbbe455e

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib

open Finset Romero2026Rel
open scoped Classical

private lemma deg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = G.degree v := by
  unfold deg
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

private lemma edgeSet_ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

private lemma sym2_mem_and_ne {n : ℕ} {v u w v' u' w' : Fin n}
    (hu : v ≠ u) (_hw : v ≠ w) (huw : u ≠ w)
    (hu' : v' ≠ u') (hw' : v' ≠ w') (huw' : u' ≠ w')
    (heq : ({s(v, u), s(v, w)} : Finset (Sym2 (Fin n))) = {s(v', u'), s(v', w')}) :
    v = v' ∧ ({u, w} : Finset (Fin n)) = {u', w'} := by
  have hv1 : s(v, u) ∈ ({s(v', u'), s(v', w')} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  have hv2 : s(v, w) ∈ ({s(v', u'), s(v', w')} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hv1 hv2
  rcases hv1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  rcases hv2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
  try (exfalso; first | exact hu h1 | exact hu h1.symm
                      | exact hu' h1 | exact hu' h1.symm | exact hw' h1 | exact hw' h1.symm
                      | exact hu h2 | exact hu h2.symm
                      | exact hu' h2 | exact hu' h2.symm | exact hw' h2 | exact hw' h2.symm
                      | exact huw h2 | exact huw h2.symm | exact huw' h2 | exact huw' h2.symm
                      | exact huw h1 | exact huw h1.symm | exact huw' h1 | exact huw' h1.symm
                      | exact huw (h1.symm.trans h2) | exact huw' (h1.symm.trans h2)
                      | exact hu (h1.trans h2.symm))
  · exact ⟨rfl, by subst h2; rfl⟩
  · exact ⟨rfl, by subst h2; exact Finset.pair_comm _ _⟩

private lemma numShocks2_eq_sum_choose_local {n : ℕ} (G : SimpleGraph (Fin n)) :
    numShocks2 G = ∑ v : Fin n, (deg G v).choose 2 := by
  unfold numShocks2
  have hcard : ∀ v : Fin n, (deg G v).choose 2 = ((G.neighborFinset v).powersetCard 2).card := by
    intro v
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, deg_eq_degree]
  simp_rw [hcard]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun (p : Σ _ : Fin n, Finset (Fin n)) _ =>
      p.snd.image (fun w => s(p.fst, w))) ?_ ?_ ?_
  · rintro ⟨v, s⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
    rcases Finset.card_eq_two.mp hp.2 with ⟨u, w, huw, rfl⟩
    have hu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hp.1 (by simp))
    have hw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (hp.1 (by simp))
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨s(v, u), s(v, w), hu, hw, ?_, ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, ?_⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact huw h2
      · exact hw.ne h1
    · simp [Finset.image_insert, Finset.image_singleton]
  · rintro ⟨v1, s1⟩ hp1 ⟨v2, s2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp1 hp2
    rcases Finset.card_eq_two.mp hp1.2 with ⟨u1, w1, huw1, rfl⟩
    rcases Finset.card_eq_two.mp hp2.2 with ⟨u2, w2, huw2, rfl⟩
    have hu1 : v1 ≠ u1 := ((SimpleGraph.mem_neighborFinset G v1 u1).mp (hp1.1 (by simp))).ne
    have hw1 : v1 ≠ w1 := ((SimpleGraph.mem_neighborFinset G v1 w1).mp (hp1.1 (by simp))).ne
    have hu2 : v2 ≠ u2 := ((SimpleGraph.mem_neighborFinset G v2 u2).mp (hp2.1 (by simp))).ne
    have hw2 : v2 ≠ w2 := ((SimpleGraph.mem_neighborFinset G v2 w2).mp (hp2.1 (by simp))).ne
    have heq' : ({s(v1, u1), s(v1, w1)} : Finset (Sym2 (Fin n))) = {s(v2, u2), s(v2, w2)} := by
      simpa [Finset.image_insert, Finset.image_singleton] using heq
    rcases sym2_mem_and_ne hu1 hw1 huw1 hu2 hw2 huw2 heq' with ⟨rfl, hs⟩
    simp [hs]
  · intro S hS
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have hu : G.Adj v u := he
    have hw : G.Adj v w := hf
    have huw : u ≠ w := fun h => hef (by rw [h])
    refine ⟨⟨v, {u, w}⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huw⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
    · simp [Finset.image_insert, Finset.image_singleton]

private lemma two_mul_choose_two_local : ∀ d : ℕ, 2 * d.choose 2 = d * (d - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih : 2 * (k + 1).choose 2 = (k + 1) * k := two_mul_choose_two_local (k + 1)
    have hrec : (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 := Nat.choose_succ_succ (k + 1) 1
    rw [hrec, Nat.choose_one_right]
    change 2 * (k + 1 + (k + 1).choose 2) = (k + 2) * (k + 1)
    linarith

private lemma choose_two_int_identity2 (d : ℕ) :
    2 * ((d.choose 2 : ℕ) : ℤ) = 4 * (d : ℤ) - 6 + ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
  have h2 := two_mul_choose_two_local d
  cases d with
  | zero => simp
  | succ k =>
    have hk : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using h2
    have hkz : (2 : ℤ) * (((k + 1).choose 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      exact_mod_cast hk
    push_cast at hkz ⊢
    linarith

private lemma quad_two_three_nonneg (d : ℕ) : 0 ≤ ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
  rcases d with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · have hk : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    push_cast
    nlinarith

private lemma hand2_degree_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1)) :
    n + 4 ≤ numShocks2 G ∧ (numShocks2 G = n + 4 ↔ ∀ v : Fin n, G.degree v = 2 ∨ G.degree v = 3) := by
  have hsum_deg : ∑ v : Fin n, deg G v = 2 * (n + 1) := by
    simp_rw [deg_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges, ← edgeSet_ncard_eq, hG.2]
  have hsum_deg_z : ∑ v : Fin n, (deg G v : ℤ) = 2 * ((n : ℤ) + 1) := by
    exact_mod_cast hsum_deg
  have hshock : 2 * (numShocks2 G : ℤ) =
      2 * ((n : ℤ) + 4) + ∑ v : Fin n, ((deg G v : ℤ) - 2) * ((deg G v : ℤ) - 3) := by
    rw [numShocks2_eq_sum_choose_local]
    push_cast
    rw [Finset.mul_sum]
    simp_rw [choose_two_int_identity2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deg_z]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_nonneg : 0 ≤ ∑ v : Fin n, ((deg G v : ℤ) - 2) * ((deg G v : ℤ) - 3) :=
    Finset.sum_nonneg fun v _ => quad_two_three_nonneg (deg G v)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq v
    have hzero : ∑ u : Fin n, ((deg G u : ℤ) - 2) * ((deg G u : ℤ) - 3) = 0 := by omega
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => quad_two_three_nonneg (deg G u))).mp
      hzero v (Finset.mem_univ v)
    rw [← deg_eq_degree]
    rcases mul_eq_zero.mp hv with h1 | h2
    · left; omega
    · right; omega
  · intro hall
    have hzero : ∑ u : Fin n, ((deg G u : ℤ) - 2) * ((deg G u : ℤ) - 3) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [deg_eq_degree]
      rcases hall u with h | h <;> simp [h]
    omega

/-! ### Part 2: Walk neighbor counts (backward direction) -/

private def walkNbrs {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n} (W : G.Walk a b)
    (w : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => s(w, x) ∈ W.edges

private lemma mem_walkNbrs_iff {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (W : G.Walk a b) (w x : Fin n) :
    x ∈ walkNbrs W w ↔ s(w, x) ∈ W.edges := by
  simp [walkNbrs]

private lemma walkNbrs_nil {n : ℕ} {G : SimpleGraph (Fin n)} (a w : Fin n) :
    walkNbrs (SimpleGraph.Walk.nil : G.Walk a a) w = ∅ := by
  ext x; simp [walkNbrs]

private lemma walkNbrs_cons {n : ℕ} {G : SimpleGraph (Fin n)} {a c b : Fin n}
    (h : G.Adj a c) (Q : G.Walk c b) (w : Fin n) :
    walkNbrs (SimpleGraph.Walk.cons h Q) w =
      (if w = a then {c} else if w = c then {a} else ∅) ∪ walkNbrs Q w := by
  ext x
  simp only [walkNbrs, SimpleGraph.Walk.edges_cons, List.mem_cons, Finset.mem_filter,
             Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hwa : w = a
  · subst hwa
    simp [h.ne]
  · by_cases hwc : w = c
    · subst hwc
      simp [hwa]
    · simp [hwa, hwc]

private lemma walkNbrs_eq_empty_of_not_mem {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (W : G.Walk a b) {w : Fin n} (hw : w ∉ W.support) : walkNbrs W w = ∅ := by
  ext x
  simp only [mem_walkNbrs_iff, Finset.notMem_empty, iff_false]
  intro he
  exact hw (W.fst_mem_support_of_mem_edges he)

private lemma path_walkNbrs_card {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {a b : Fin n} (P : G.Walk a b), P.IsPath → a ≠ b → ∀ w : Fin n,
      (walkNbrs P w).card =
        if w ∉ P.support then 0
        else if w = a ∨ w = b then 1
        else 2
  | a, _, .nil, _, hab, _ => False.elim (hab rfl)
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ h Q, hP, _, w => by
    have ha_not : a ∉ Q.support := by
      have hnd := hP.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hQ : Q.IsPath := hP.of_cons
    have hQempty : walkNbrs Q a = ∅ := walkNbrs_eq_empty_of_not_mem Q ha_not
    rw [walkNbrs_cons]
    cases Q with
    | nil =>
      rw [walkNbrs_nil, Finset.union_empty]
      by_cases hwa : w = a
      · subst w
        simp [SimpleGraph.Walk.support_cons]
      · by_cases hwb : w = b
        · subst w
          simp [hwa, SimpleGraph.Walk.support_cons]
        · simp [hwa, hwb, SimpleGraph.Walk.support_cons]
    | @cons _ d _ h2 Q' =>
      have hne_cb : c ≠ b := by
        intro heq
        subst heq
        have hnd := hQ.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (SimpleGraph.Walk.end_mem_support _)
      have ih := path_walkNbrs_card (SimpleGraph.Walk.cons h2 Q') hQ hne_cb w
      by_cases hwa : w = a
      · subst w
        simp [hQempty, SimpleGraph.Walk.support_cons]
      · by_cases hwc : w = c
        · subst w
          have ha_not_Q : a ∉ walkNbrs (SimpleGraph.Walk.cons h2 Q') c := by
            rw [mem_walkNbrs_iff]
            intro he
            exact ha_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he)
          have hcard_Q : (walkNbrs (SimpleGraph.Walk.cons h2 Q') c).card = 1 := by
            simpa [SimpleGraph.Walk.start_mem_support] using ih
          have hc_mem : c ∈ (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h2 Q')).support := by
            simp [SimpleGraph.Walk.support_cons]
          rw [if_neg hwa, if_pos rfl, Finset.singleton_union, Finset.card_insert_of_notMem ha_not_Q,
              hcard_Q, if_neg (not_not.mpr hc_mem), if_neg (by push Not; exact ⟨hwa, hne_cb⟩)]
        · rw [if_neg hwa, if_neg hwc, Finset.empty_union, ih]
          have hmem_iff : w ∈ (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h2 Q')).support ↔
              w ∈ (SimpleGraph.Walk.cons h2 Q').support := by
            simp [SimpleGraph.Walk.support_cons, hwa]
          simp [hwa, hwc]

private lemma cycle_walkNbrs_card {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (C : G.Walk a a) (hC : C.IsCycle) (w : Fin n) :
    (walkNbrs C w).card = if w ∈ C.support then 2 else 0 := by
  cases C with
  | nil => exact False.elim (hC.ne_nil rfl)
  | @cons _ c _ h Q =>
    have hQpath : Q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnd := hC.support_nodup
      simpa [SimpleGraph.Walk.support_cons] using hnd
    have hne_ca : c ≠ a := h.ne.symm
    have hnot_edge : s(a, c) ∉ Q.edges := by
      have hend := hC.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hend
      exact hend.1
    have hQcard := path_walkNbrs_card Q hQpath hne_ca w
    rw [walkNbrs_cons]
    have hmem_iff : w ∈ (SimpleGraph.Walk.cons h Q).support ↔ w ∈ Q.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact ⟨fun h' => h'.elim (fun hwa => hwa ▸ Q.end_mem_support) id, Or.inr⟩
    by_cases hwa : w = a
    · subst hwa
      have hc_not : c ∉ walkNbrs Q w := by
        rw [mem_walkNbrs_iff]; exact hnot_edge
      have hw_mem : w ∈ Q.support := Q.end_mem_support
      have h1 : (walkNbrs Q w).card = 1 := by simpa [hw_mem] using hQcard
      rw [if_pos rfl, Finset.singleton_union, Finset.card_insert_of_notMem hc_not, h1,
          if_pos (hmem_iff.mpr hw_mem)]
    · by_cases hwc : w = c
      · subst hwc
        have ha_not : a ∉ walkNbrs Q w := by
          rw [mem_walkNbrs_iff, Sym2.eq_swap]; exact hnot_edge
        have hw_mem : w ∈ Q.support := Q.start_mem_support
        have h1 : (walkNbrs Q w).card = 1 := by simpa [hw_mem] using hQcard
        rw [if_neg hwa, if_pos rfl, Finset.singleton_union, Finset.card_insert_of_notMem ha_not, h1,
            if_pos (hmem_iff.mpr hw_mem)]
      · simp only [hwa, hwc, ↓reduceIte, Finset.empty_union, hQcard, hmem_iff]
        by_cases hwQ : w ∈ Q.support
        · simp [hwQ]
        · simp [hwQ]

private lemma degree_of_three_walks {n : ℕ} (G : SimpleGraph (Fin n))
    {a1 b1 a2 b2 a3 b3 : Fin n}
    (W1 : G.Walk a1 b1) (W2 : G.Walk a2 b2) (W3 : G.Walk a3 b3)
    (h12 : ∀ e, e ∈ W1.edges → e ∉ W2.edges)
    (h13 : ∀ e, e ∈ W1.edges → e ∉ W3.edges)
    (h23 : ∀ e, e ∈ W2.edges → e ∉ W3.edges)
    (hcov : ∀ e, e ∈ G.edgeSet ↔ e ∈ W1.edges ∨ e ∈ W2.edges ∨ e ∈ W3.edges)
    (w : Fin n) :
    G.degree w = (walkNbrs W1 w).card + (walkNbrs W2 w).card + (walkNbrs W3 w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hunion : G.neighborFinset w = walkNbrs W1 w ∪ (walkNbrs W2 w ∪ walkNbrs W3 w) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_walkNbrs_iff]
    exact hcov s(w, x)
  have hd1 : Disjoint (walkNbrs W1 w) (walkNbrs W2 w ∪ walkNbrs W3 w) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx23
    rw [mem_walkNbrs_iff] at hx1
    rw [Finset.mem_union, mem_walkNbrs_iff, mem_walkNbrs_iff] at hx23
    rcases hx23 with hx2 | hx3
    · exact h12 _ hx1 hx2
    · exact h13 _ hx1 hx3
  have hd23 : Disjoint (walkNbrs W2 w) (walkNbrs W3 w) := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rw [mem_walkNbrs_iff] at hx2 hx3
    exact h23 _ hx2 hx3
  rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23]
  omega

private lemma degrees_of_theta {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsThetaGraph G) :
    ∀ w : Fin n, G.degree w = 2 ∨ G.degree w = 3 := by
  rcases h with ⟨u, v, P, Q, R, ⟨huv, hP, hQ, hR, hPQ, hPR, hQR, hePQ, hePR, heQR⟩, hverts, hedges⟩
  intro w
  rw [degree_of_three_walks G P Q R hePQ hePR heQR hedges w]
  rw [path_walkNbrs_card P hP huv w, path_walkNbrs_card Q hQ huv w, path_walkNbrs_card R hR huv w]
  by_cases hwu : w = u
  · subst hwu; right; simp [P.start_mem_support, Q.start_mem_support, R.start_mem_support]
  · by_cases hwv : w = v
    · subst hwv; right; simp [P.end_mem_support, Q.end_mem_support, R.end_mem_support]
    · left
      rcases hverts w with hwP | hwQ | hwR
      · have hwQ : w ∉ Q.support := fun h => by rcases hPQ w hwP h with rfl | rfl <;> contradiction
        have hwR : w ∉ R.support := fun h => by rcases hPR w hwP h with rfl | rfl <;> contradiction
        simp [hwP, hwQ, hwR, hwu, hwv]
      · have hwP : w ∉ P.support := fun h => by rcases hPQ w h hwQ with rfl | rfl <;> contradiction
        have hwR : w ∉ R.support := fun h => by rcases hQR w hwQ h with rfl | rfl <;> contradiction
        simp [hwP, hwQ, hwR, hwu, hwv]
      · have hwP : w ∉ P.support := fun h => by rcases hPR w h hwR with rfl | rfl <;> contradiction
        have hwQ : w ∉ Q.support := fun h => by rcases hQR w h hwR with rfl | rfl <;> contradiction
        simp [hwP, hwQ, hwR, hwu, hwv]

private lemma degrees_of_barbell {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsBarbellGraph G) :
    ∀ w : Fin n, G.degree w = 2 ∨ G.degree w = 3 := by
  rcases h with ⟨a, b, C1, C2, P, hC1, hC2, hP, h12, hP1, hP2, hverts, hedges⟩
  have hab : a ≠ b := fun heq => h12 a C1.start_mem_support (heq ▸ C2.start_mem_support)
  have he12 : ∀ e, e ∈ C1.edges → e ∉ C2.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y => exact h12 x (C1.fst_mem_support_of_mem_edges h1) (C2.fst_mem_support_of_mem_edges h2)
  have he1P : ∀ e, e ∈ C1.edges → e ∉ P.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      have hx1 : x ∈ C1.support := C1.fst_mem_support_of_mem_edges h1
      have hy1 : y ∈ C1.support := C1.snd_mem_support_of_mem_edges h1
      have hxP : x ∈ P.support := P.fst_mem_support_of_mem_edges h2
      have hyP : y ∈ P.support := P.snd_mem_support_of_mem_edges h2
      have hxa : x = a := hP1 x hxP hx1
      have hya : y = a := hP1 y hyP hy1
      have hadj : G.Adj x y := C1.adj_of_mem_edges h1
      exact hadj.ne (hxa.trans hya.symm)
  have he2P : ∀ e, e ∈ C2.edges → e ∉ P.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      have hx2 : x ∈ C2.support := C2.fst_mem_support_of_mem_edges h1
      have hy2 : y ∈ C2.support := C2.snd_mem_support_of_mem_edges h1
      have hxP : x ∈ P.support := P.fst_mem_support_of_mem_edges h2
      have hyP : y ∈ P.support := P.snd_mem_support_of_mem_edges h2
      have hxb : x = b := hP2 x hxP hx2
      have hyb : y = b := hP2 y hyP hy2
      have hadj : G.Adj x y := C2.adj_of_mem_edges h1
      exact hadj.ne (hxb.trans hyb.symm)
  intro w
  rw [degree_of_three_walks G C1 C2 P he12 he1P he2P hedges w]
  rw [cycle_walkNbrs_card C1 hC1 w, cycle_walkNbrs_card C2 hC2 w, path_walkNbrs_card P hP hab w]
  by_cases hwa : w = a
  · subst hwa
    have hw2 : w ∉ C2.support := h12 w C1.start_mem_support
    right
    simp [C1.start_mem_support, hw2, P.start_mem_support]
  · by_cases hwb : w = b
    · subst hwb
      have hw1 : w ∉ C1.support := fun h => h12 w h C2.start_mem_support
      right
      simp [hw1, C2.start_mem_support, P.end_mem_support]
    · left
      rcases hverts w with hw1 | hw2 | hwP
      · have hw2 : w ∉ C2.support := h12 w hw1
        have hwP : w ∉ P.support := fun h => hwa (hP1 w h hw1)
        simp [hw1, hw2, hwP]
      · have hw1 : w ∉ C1.support := fun h => h12 w h hw2
        have hwP : w ∉ P.support := fun h => hwb (hP2 w h hw2)
        simp [hw1, hw2, hwP]
      · have hw1 : w ∉ C1.support := fun h => hwa (hP1 w hwP h)
        have hw2 : w ∉ C2.support := fun h => hwb (hP2 w hwP h)
        simp [hw1, hw2, hwP, hwa, hwb]

/-! ### Part 3: Forward direction — thread tracer and classification -/

private structure GoodThread {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (a b : Fin n) where
  walk : G.Walk a b
  ha : a = u ∨ a = v
  hb : b = u ∨ b = v
  hlen : 0 < walk.length
  hcyc : ∀ (h : a = b), (h ▸ walk).IsCycle
  hpath : a ≠ b → walk.IsPath
  hint : ∀ (i : ℕ), 0 < i → (hi : i + 1 < walk.support.length) →
    walk.support[i]'(by omega) ≠ u ∧ walk.support[i]'(by omega) ≠ v

private lemma walk_support_adj_succ {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj p.support[i] p.support[i + 1] :=
  List.isChain_iff_getElem.mp p.isChain_adj_support i hi

private lemma walk_support_edge_succ {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    s(p.support[i], p.support[i + 1]) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h q ih =>
    cases i with
    | zero =>
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons]
    | succ j =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.getElem_cons_succ,
                 List.mem_cons]
      right
      exact ih j (by simpa [SimpleGraph.Walk.support_cons] using hi)

private lemma walk_support_getElem_last {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 = p.support.length) :
    p.support[i]'(by omega) = b := by
  have hlast := p.getLast_support
  rw [List.getLast_eq_getElem] at hlast
  have heq : i = p.support.length - 1 := by omega
  subst heq
  exact hlast

private lemma other_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) {z prev : Fin n}
    (hdeg : G.degree z = 2) (hadj : G.Adj prev z) :
    ∃ nxt : Fin n, G.Adj z nxt ∧ nxt ≠ prev ∧ G.neighborFinset z = {prev, nxt} := by
  have hmem : prev ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z prev).mpr hadj.symm
  have hcard : (G.neighborFinset z).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hne : (G.neighborFinset z \ {prev}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem),
        Finset.card_singleton, hcard]
    omega
  obtain ⟨nxt, hnxt⟩ := hne
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hnxt
  refine ⟨nxt, hnxt.1, hnxt.2, ?_⟩
  have hsub : ({prev, nxt} : Finset (Fin n)) ⊆ G.neighborFinset z := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hadj.symm
    · exact hnxt.1
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair (Ne.symm hnxt.2)])).symm

private lemma goodThread_internal_edges {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (T : GoodThread G u v a b)
    {z : Fin n} (hz : z ∈ T.walk.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∀ y, G.Adj z y → s(z, y) ∈ T.walk.edges := by
  have hcard : (walkNbrs T.walk z).card = 2 := by
    by_cases hab : a = b
    · subst hab
      rw [cycle_walkNbrs_card T.walk (T.hcyc rfl) z]
      simp [hz]
    · rw [path_walkNbrs_card T.walk (T.hpath hab) hab z]
      have hza : z ≠ a := by rcases T.ha with rfl | rfl <;> assumption
      have hzb : z ≠ b := by rcases T.hb with rfl | rfl <;> assumption
      simp [hz, hza, hzb]
  have hsub : walkNbrs T.walk z ⊆ G.neighborFinset z := by
    intro y hy
    rw [mem_walkNbrs_iff] at hy
    rw [SimpleGraph.mem_neighborFinset]
    exact T.walk.adj_of_mem_edges hy
  have heq : walkNbrs T.walk z = G.neighborFinset z := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 z hzu hzv, hcard]
  intro y hy
  have : y ∈ walkNbrs T.walk z := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hy
  exact (mem_walkNbrs_iff T.walk z y).mp this

private lemma path_internal_edges {n : ℕ} {G : SimpleGraph (Fin n)} {u v a cur : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (P : G.Walk a cur) (hP : P.IsPath)
    (hint : ∀ (i : ℕ), 0 < i → (hi : i + 1 < P.support.length) →
      P.support[i]'(by omega) ≠ u ∧ P.support[i]'(by omega) ≠ v)
    (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < P.support.length) :
    G.neighborFinset (P.support[j]'(by omega)) =
      {P.support[j - 1]'(by omega), P.support[j + 1]'(by omega)} := by
  have hz := hint j hj0 hj1
  have h1 : G.Adj (P.support[j - 1]'(by omega)) (P.support[j]'(by omega)) := by
    have := walk_support_adj_succ P (j - 1) (by omega)
    simpa [Nat.sub_add_cancel hj0] using this
  have h2 : G.Adj (P.support[j]'(by omega)) (P.support[j + 1]'(by omega)) :=
    walk_support_adj_succ P j hj1
  have hne : P.support[j - 1]'(by omega) ≠ P.support[j + 1]'(by omega) := by
    intro heq
    have := hP.support_nodup.getElem_inj_iff.mp heq
    omega
  have hsub : ({P.support[j - 1]'(by omega), P.support[j + 1]'(by omega)} : Finset (Fin n)) ⊆
      G.neighborFinset (P.support[j]'(by omega)) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1.symm
    · exact h2
  have hcard : (G.neighborFinset (P.support[j]'(by omega))).card ≤
      ({P.support[j - 1]'(by omega), P.support[j + 1]'(by omega)} : Finset (Fin n)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 _ hz.1 hz.2, Finset.card_pair hne]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma extend_path_to_thread {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2) :
    ∀ fuel : ℕ, ∀ {a cur : Fin n} (P : G.Walk a cur),
      (a = u ∨ a = v) → P.IsPath → (hlen : 0 < P.length) →
      (∀ (i : ℕ), 0 < i → (hi : i + 1 < P.support.length) →
        P.support[i]'(by omega) ≠ u ∧ P.support[i]'(by omega) ≠ v) →
      n - P.support.length ≤ fuel →
      ∃ (b : Fin n) (T : GoodThread G u v a b),
        T.walk.support[1]'(by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega) =
          P.support[1]'(by simp [SimpleGraph.Walk.length_support]; omega)
  | fuel, a, cur, P, ha, hP, hlen, hint, hfuel => by
    by_cases hcur : cur = u ∨ cur = v
    · have hne : a ≠ cur := by
        intro heq; subst heq
        have hlen0 : P.length = 0 := by
          cases P with
          | nil => rfl
          | cons h Q =>
            have hnd := hP.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact False.elim (hnd.1 Q.end_mem_support)
        omega
      exact ⟨cur, ⟨P, ha, hcur, hlen, fun heq => False.elim (hne heq), fun _ => hP, hint⟩, rfl⟩
    · have hcu : cur ≠ u := fun h => hcur (Or.inl h)
      have hcv : cur ≠ v := fun h => hcur (Or.inr h)
      have hsupp_len : P.support.length = P.length + 1 := P.length_support
      have hlast : P.support[P.length]'(by omega) = cur :=
        walk_support_getElem_last P P.length (by omega)
      have hprev_adj : G.Adj (P.support[P.length - 1]'(by omega)) cur := by
        have := walk_support_adj_succ P (P.length - 1) (by omega)
        simpa [Nat.sub_add_cancel hlen, hlast] using this
      obtain ⟨nxt, hnxt_adj, hnxt_ne_prev, _⟩ := other_neighbor G (hdeg2 cur hcu hcv) hprev_adj
      by_cases hmem : nxt ∈ P.support
      · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
        have hj_not_last : j ≠ P.length := by
          intro h; subst h; exact hnxt_adj.ne (hlast.symm.trans hj_eq)
        have hj_not_prev : j ≠ P.length - 1 := by
          intro h; subst h; exact hnxt_ne_prev hj_eq.symm
        have hj0 : j = 0 := by
          by_contra hjpos
          have hnf := path_internal_edges hdeg2 P hP hint j (by omega) (by omega)
          have hcur_mem : cur ∈ G.neighborFinset (P.support[j]'hj) := by
            rw [SimpleGraph.mem_neighborFinset, hj_eq]
            exact hnxt_adj.symm
          rw [hnf] at hcur_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcur_mem
          rcases hcur_mem with h1 | h2
          · have := hP.support_nodup.getElem_inj_iff.mp (hlast.trans h1); omega
          · have := hP.support_nodup.getElem_inj_iff.mp (hlast.trans h2); omega
        subst hj0
        have ha_eq_nxt : a = nxt := by simpa using hj_eq
        subst ha_eq_nxt
        have hlen2 : 2 ≤ P.length := by
          by_contra hlt
          have h1 : P.length = 1 := by omega
          have hprev0 : P.support[P.length - 1]'(by omega) = a := by
            have : P.length - 1 = 0 := by omega
            simp [this]
          exact hnxt_ne_prev hprev0.symm
        let C : G.Walk a a := P.concat hnxt_adj
        have hC_cyc : C.IsCycle := by
          have hnot_mem : s(cur, a) ∉ P.edges := by
            intro he
            cases P with
            | nil => simp at hlen
            | @cons _ x _ hax Q =>
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
              rcases he with h1 | h2
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨rfl, rfl⟩ | ⟨hca, _⟩
                · exact hnxt_adj.ne rfl
                · have hlenQ : Q.length = 0 := by
                    cases Q with
                    | nil => rfl
                    | cons h2' Q' =>
                      have hnd := hP.support_nodup
                      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                      have hnd2 := hnd.2
                      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
                      exact False.elim (hnd2.1 (hca ▸ Q'.end_mem_support))
                  simp [hlenQ] at hlen2
              · have ha_mem_Q : a ∈ Q.support := Q.snd_mem_support_of_mem_edges h2
                have hnd := hP.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 ha_mem_Q
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨?_⟩, ?_, ?_⟩
          · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
            refine ⟨hP.edges_nodup, List.nodup_singleton _, ?_⟩
            intro e he1 f hf2
            rw [List.mem_singleton] at hf2
            subst hf2
            exact fun hef => hnot_mem (hef ▸ he1)
          · intro hnil
            have := congrArg SimpleGraph.Walk.length hnil
            simp [C] at this
          · have hsupp_eq : C.support = P.support ++ [a] := P.support_concat hnxt_adj
            rw [hsupp_eq]
            have hP_cons : P.support = a :: P.support.tail := by
              cases P with
              | nil => simp
              | cons _ _ => simp
            have hndP : P.support.Nodup := hP.support_nodup
            rw [hP_cons, List.nodup_cons] at hndP
            rw [hP_cons, List.cons_append, List.tail_cons, List.nodup_append]
            refine ⟨hndP.2, List.nodup_singleton _, ?_⟩
            intro x hx1 y hy2
            rw [List.mem_singleton] at hy2
            subst hy2
            exact fun hxy => hndP.1 (hxy ▸ hx1)
        have hC_supp : C.support = P.support ++ [a] := P.support_concat hnxt_adj
        have hC_int : ∀ (i : ℕ), 0 < i → (hi1 : i + 1 < C.support.length) →
            C.support[i]'(by omega) ≠ u ∧ C.support[i]'(by omega) ≠ v := by
          intro i hi0 hi1
          have hiP : i < P.support.length := by rw [hC_supp] at hi1; simp at hi1; omega
          have hget : C.support[i]'(by omega) = P.support[i]'hiP := by
            simp [hC_supp, List.getElem_append_left hiP]
          rw [hget]
          by_cases hlast_i : i + 1 = P.support.length
          · have : P.support[i]'hiP = cur := walk_support_getElem_last P i hlast_i
            rw [this]; exact ⟨hcu, hcv⟩
          · exact hint i hi0 (by omega)
        refine ⟨a, ⟨C, ha, ha, by simp [C], fun _ => hC_cyc, fun hne => False.elim (hne rfl), hC_int⟩, ?_⟩
        simp [hC_supp, List.getElem_append_left (show 1 < P.support.length by omega)]
      · cases fuel with
        | zero =>
          have hcard_P : P.support.length < n := by
            have hlt : P.support.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, ?_⟩
              intro heq
              have : nxt ∈ P.support.toFinset := by rw [heq]; exact Finset.mem_univ _
              exact hmem (List.mem_toFinset.mp this)
            rw [List.toFinset_card_of_nodup hP.support_nodup, Finset.card_univ, Fintype.card_fin] at hlt
            exact hlt
          omega
        | succ fuel' =>
          let P' : G.Walk a nxt := P.concat hnxt_adj
          have hP'_path : P'.IsPath := hP.concat hmem hnxt_adj
          have hP'_supp : P'.support = P.support ++ [nxt] := P.support_concat hnxt_adj
          have hP'_int : ∀ (i : ℕ), 0 < i → (hi1 : i + 1 < P'.support.length) →
              P'.support[i]'(by omega) ≠ u ∧ P'.support[i]'(by omega) ≠ v := by
            intro i hi0 hi1
            have hiP : i < P.support.length := by rw [hP'_supp] at hi1; simp at hi1; omega
            have hget : P'.support[i]'(by omega) = P.support[i]'hiP := by
              simp [hP'_supp, List.getElem_append_left hiP]
            rw [hget]
            by_cases hlast_i : i + 1 = P.support.length
            · have : P.support[i]'hiP = cur := walk_support_getElem_last P i hlast_i
              rw [this]; exact ⟨hcu, hcv⟩
            · exact hint i hi0 (by omega)
          have hfuel' : n - P'.support.length ≤ fuel' := by
            rw [hP'_supp]; simp; omega
          obtain ⟨b, T, hT1⟩ := extend_path_to_thread hdeg2 fuel' P' ha hP'_path (by simp [P']) hP'_int hfuel'
          refine ⟨b, T, ?_⟩
          rw [hT1]
          simp [hP'_supp, List.getElem_append_left (show 1 < P.support.length by omega)]

private lemma exists_thread_from_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {u v a x : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (ha : a = u ∨ a = v) (hax : G.Adj a x) :
    ∃ (b : Fin n) (T : GoodThread G u v a b),
      T.walk.support[1]'(by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega) = x := by
  let P : G.Walk a x := SimpleGraph.Walk.cons hax SimpleGraph.Walk.nil
  have hP : P.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hax.ne])
  have hint : ∀ (i : ℕ), 0 < i → (hi : i + 1 < P.support.length) →
      P.support[i]'(by omega) ≠ u ∧ P.support[i]'(by omega) ≠ v := by
    intro i hi0 hi1; simp [P] at hi1; omega
  obtain ⟨b, T, hT1⟩ := extend_path_to_thread hdeg2 n P ha hP (by simp [P]) hint (by omega)
  exact ⟨b, T, by simpa [P] using hT1⟩

private lemma goodThread_first_edge {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b : Fin n}
    (T : GoodThread G u v a b) :
    s(a, T.walk.support[1]'(by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∈ T.walk.edges := by
  have h := walk_support_edge_succ T.walk 0 (by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega)
  simpa using h



private lemma walk_avoid_thread_aux {n : ℕ} {G : SimpleGraph (Fin n)} {u v a1 b1 : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (T1 : GoodThread G u v a1 b1) :
    ∀ {x b2 : Fin n} (Q : G.Walk x b2),
      (x ∈ T1.walk.support → x = u ∨ x = v) →
      (∀ (i : ℕ), (hi : i + 1 < Q.support.length) →
        Q.support[i]'(by omega) ≠ u ∧ Q.support[i]'(by omega) ≠ v) →
      (∀ w ∈ Q.support, w ∈ T1.walk.support → w = u ∨ w = v) ∧
      (∀ e ∈ Q.edges, e ∉ T1.walk.edges)
  | x, _, .nil, hx, _ => by
    refine ⟨?_, ?_⟩
    · intro w hw h1
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact hx h1
    · intro e he; simp at he
  | x, b2, @SimpleGraph.Walk.cons _ _ _ x' _ h Q', hx, hint => by
    have hx_not_uv : x ≠ u ∧ x ≠ v := by
      have := hint 0 (by simp [SimpleGraph.Walk.support_cons])
      simpa using this
    have hx_not_T1 : x ∉ T1.walk.support := by
      intro hmem
      rcases hx hmem with rfl | rfl
      · exact hx_not_uv.1 rfl
      · exact hx_not_uv.2 rfl
    have he_not : s(x, x') ∉ T1.walk.edges := by
      intro he
      exact hx_not_T1 (T1.walk.fst_mem_support_of_mem_edges he)
    have hx'_ok : x' ∈ T1.walk.support → x' = u ∨ x' = v := by
      intro hmem
      by_contra hnot
      have hxu : x' ≠ u := fun h' => hnot (Or.inl h')
      have hxv : x' ≠ v := fun h' => hnot (Or.inr h')
      have hin := goodThread_internal_edges hdeg2 T1 hmem hxu hxv x h.symm
      rw [Sym2.eq_swap] at hin
      exact he_not hin
    have hint' : ∀ (i : ℕ), (hi : i + 1 < Q'.support.length) →
        Q'.support[i]'(by omega) ≠ u ∧ Q'.support[i]'(by omega) ≠ v := by
      intro i hi
      have := hint (i + 1) (by simpa [SimpleGraph.Walk.support_cons] using hi)
      simpa [SimpleGraph.Walk.support_cons] using this
    have ⟨hvQ', heQ'⟩ := walk_avoid_thread_aux hdeg2 T1 Q' hx'_ok hint'
    refine ⟨?_, ?_⟩
    · intro w hw h1
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hx h1
      · exact hvQ' w hw' h1
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact he_not
      · exact heQ' e he'

private lemma goodThread_disjoint_of_first_edge_not_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v a1 b1 a2 b2 : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (T1 : GoodThread G u v a1 b1) (T2 : GoodThread G u v a2 b2)
    (hfirst : s(a2, T2.walk.support[1]'(by have := T2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      T1.walk.edges) :
    (∀ w, w ∈ T2.walk.support → w ∈ T1.walk.support → w = u ∨ w = v) ∧
    (∀ e, e ∈ T2.walk.edges → e ∉ T1.walk.edges) := by
  cases hW2 : T2.walk with
  | nil =>
    have := T2.hlen; simp [hW2] at this
  | @cons _ x _ h Q =>
    have hfirst' : s(a2, x) ∉ T1.walk.edges := by
      simpa [hW2, SimpleGraph.Walk.support_cons] using hfirst
    have hx_ok : x ∈ T1.walk.support → x = u ∨ x = v := by
      intro hmem
      by_contra hnot
      have hxu : x ≠ u := fun h' => hnot (Or.inl h')
      have hxv : x ≠ v := fun h' => hnot (Or.inr h')
      have hin := goodThread_internal_edges hdeg2 T1 hmem hxu hxv a2 h.symm
      rw [Sym2.eq_swap] at hin
      exact hfirst' hin
    have hintQ : ∀ (i : ℕ), (hi : i + 1 < Q.support.length) →
        Q.support[i]'(by omega) ≠ u ∧ Q.support[i]'(by omega) ≠ v := by
      intro i hi
      have hsuppQ := Q.length_support
      have := T2.hint (i + 1) (by omega) (by simp [hW2, SimpleGraph.Walk.support_cons]; omega)
      simpa [hW2, SimpleGraph.Walk.support_cons] using this
    have ⟨hvQ, heQ⟩ := walk_avoid_thread_aux hdeg2 T1 Q hx_ok hintQ
    refine ⟨?_, ?_⟩
    · intro w hw h1
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact T2.ha
      · exact hvQ w hw' h1
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hfirst'
      · exact heQ e he'

private lemma walk_mem_closed {n : ℕ} {G : SimpleGraph (Fin n)} (S : Set (Fin n))
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) :
    ∀ {a b : Fin n} (_ : G.Walk a b), a ∈ S → b ∈ S
  | _, _, .nil, ha => ha
  | _, _, .cons hadj q, ha => walk_mem_closed S hclosed q (hclosed _ _ ha hadj)

private lemma three_threads_cover {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hconn : G.Connected) (hdegu : G.degree u = 3) (hdegv : G.degree v = 3)
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    {a1 b1 a2 b2 a3 b3 : Fin n}
    (T1 : GoodThread G u v a1 b1) (T2 : GoodThread G u v a2 b2) (T3 : GoodThread G u v a3 b3)
    (h12 : ∀ e, e ∈ T1.walk.edges → e ∉ T2.walk.edges)
    (h13 : ∀ e, e ∈ T1.walk.edges → e ∉ T3.walk.edges)
    (h23 : ∀ e, e ∈ T2.walk.edges → e ∉ T3.walk.edges)
    (hu_cov : (walkNbrs T1.walk u).card + (walkNbrs T2.walk u).card + (walkNbrs T3.walk u).card = 3)
    (hv_cov : (walkNbrs T1.walk v).card + (walkNbrs T2.walk v).card + (walkNbrs T3.walk v).card = 3)
    (hu_mem : u ∈ T1.walk.support ∨ u ∈ T2.walk.support ∨ u ∈ T3.walk.support) :
    (∀ w : Fin n, w ∈ T1.walk.support ∨ w ∈ T2.walk.support ∨ w ∈ T3.walk.support) ∧
    (∀ e, e ∈ G.edgeSet ↔ e ∈ T1.walk.edges ∨ e ∈ T2.walk.edges ∨ e ∈ T3.walk.edges) := by
  have hall_edges_at : ∀ w, (w ∈ T1.walk.support ∨ w ∈ T2.walk.support ∨ w ∈ T3.walk.support) →
      ∀ y, G.Adj w y → s(w, y) ∈ T1.walk.edges ∨ s(w, y) ∈ T2.walk.edges ∨ s(w, y) ∈ T3.walk.edges := by
    intro w hw y hy
    by_cases hwu : w = u
    · subst w
      have hsub : walkNbrs T1.walk u ∪ (walkNbrs T2.walk u ∪ walkNbrs T3.walk u) ⊆ G.neighborFinset u := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
        rcases hx with h1 | h2 | h3
        · exact T1.walk.adj_of_mem_edges h1
        · exact T2.walk.adj_of_mem_edges h2
        · exact T3.walk.adj_of_mem_edges h3
      have hd1 : Disjoint (walkNbrs T1.walk u) (walkNbrs T2.walk u ∪ walkNbrs T3.walk u) := by
        rw [Finset.disjoint_left]; intro x hx1 hx23
        rw [mem_walkNbrs_iff] at hx1; simp only [Finset.mem_union, mem_walkNbrs_iff] at hx23
        rcases hx23 with h2 | h3
        · exact h12 _ hx1 h2
        · exact h13 _ hx1 h3
      have hd23 : Disjoint (walkNbrs T2.walk u) (walkNbrs T3.walk u) := by
        rw [Finset.disjoint_left]; intro x hx2 hx3
        rw [mem_walkNbrs_iff] at hx2 hx3; exact h23 _ hx2 hx3
      have hcard_eq : (walkNbrs T1.walk u ∪ (walkNbrs T2.walk u ∪ walkNbrs T3.walk u)).card =
          (G.neighborFinset u).card := by
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
            SimpleGraph.card_neighborFinset_eq_degree, hdegu]
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hym : y ∈ walkNbrs T1.walk u ∪ (walkNbrs T2.walk u ∪ walkNbrs T3.walk u) := by
        rw [heq, SimpleGraph.mem_neighborFinset]; exact hy
      simpa [Finset.mem_union, mem_walkNbrs_iff] using hym
    · by_cases hwv : w = v
      · subst w
        have hsub : walkNbrs T1.walk v ∪ (walkNbrs T2.walk v ∪ walkNbrs T3.walk v) ⊆ G.neighborFinset v := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
          rcases hx with h1 | h2 | h3
          · exact T1.walk.adj_of_mem_edges h1
          · exact T2.walk.adj_of_mem_edges h2
          · exact T3.walk.adj_of_mem_edges h3
        have hd1 : Disjoint (walkNbrs T1.walk v) (walkNbrs T2.walk v ∪ walkNbrs T3.walk v) := by
          rw [Finset.disjoint_left]; intro x hx1 hx23
          rw [mem_walkNbrs_iff] at hx1; simp only [Finset.mem_union, mem_walkNbrs_iff] at hx23
          rcases hx23 with h2 | h3
          · exact h12 _ hx1 h2
          · exact h13 _ hx1 h3
        have hd23 : Disjoint (walkNbrs T2.walk v) (walkNbrs T3.walk v) := by
          rw [Finset.disjoint_left]; intro x hx2 hx3
          rw [mem_walkNbrs_iff] at hx2 hx3; exact h23 _ hx2 hx3
        have hcard_eq : (walkNbrs T1.walk v ∪ (walkNbrs T2.walk v ∪ walkNbrs T3.walk v)).card =
            (G.neighborFinset v).card := by
          rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
              SimpleGraph.card_neighborFinset_eq_degree, hdegv]
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hym : y ∈ walkNbrs T1.walk v ∪ (walkNbrs T2.walk v ∪ walkNbrs T3.walk v) := by
          rw [heq, SimpleGraph.mem_neighborFinset]; exact hy
        simpa [Finset.mem_union, mem_walkNbrs_iff] using hym
      · rcases hw with h1 | h2 | h3
        · exact Or.inl (goodThread_internal_edges hdeg2 T1 h1 hwu hwv y hy)
        · exact Or.inr (Or.inl (goodThread_internal_edges hdeg2 T2 h2 hwu hwv y hy))
        · exact Or.inr (Or.inr (goodThread_internal_edges hdeg2 T3 h3 hwu hwv y hy))
  have hverts : ∀ w : Fin n, w ∈ T1.walk.support ∨ w ∈ T2.walk.support ∨ w ∈ T3.walk.support := by
    intro w
    obtain ⟨q⟩ := hconn u w
    refine walk_mem_closed {x | x ∈ T1.walk.support ∨ x ∈ T2.walk.support ∨ x ∈ T3.walk.support} ?_ q hu_mem
    intro a b ha hab
    rcases hall_edges_at a ha b hab with h1 | h2 | h3
    · exact Or.inl (T1.walk.snd_mem_support_of_mem_edges h1)
    · exact Or.inr (Or.inl (T2.walk.snd_mem_support_of_mem_edges h2))
    · exact Or.inr (Or.inr (T3.walk.snd_mem_support_of_mem_edges h3))
  refine ⟨hverts, fun e => ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    constructor
    · intro hxy
      exact hall_edges_at x (hverts x) y hxy
    · rintro (h1 | h2 | h3)
      · exact T1.walk.adj_of_mem_edges h1
      · exact T2.walk.adj_of_mem_edges h2
      · exact T3.walk.adj_of_mem_edges h3

private lemma goodThread_not_mem_other_end {n : ℕ} {G : SimpleGraph (Fin n)} {u v a : Fin n}
    (huv : u ≠ v) (T : GoodThread G u v a a) :
    (a = u → v ∉ T.walk.support) ∧ (a = v → u ∉ T.walk.support) := by
  constructor
  · rintro rfl hv
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hv
    by_cases hi0 : i = 0
    · subst hi0; simp at hi_eq; exact huv hi_eq
    · by_cases hilast : i + 1 = T.walk.support.length
      · have := walk_support_getElem_last T.walk i hilast
        exact huv (this.symm.trans hi_eq)
      · exact (T.hint i (by omega) (by omega)).2 hi_eq
  · rintro rfl hu
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0; simp at hi_eq; exact huv hi_eq.symm
    · by_cases hilast : i + 1 = T.walk.support.length
      · have := walk_support_getElem_last T.walk i hilast
        exact huv (hi_eq.symm.trans this)
      · exact (T.hint i (by omega) (by omega)).1 hi_eq

private lemma barbell_from_cycle_at_u {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hconn : G.Connected) (huv : u ≠ v) (hdegu : G.degree u = 3) (hdegv : G.degree v = 3)
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (C1 : GoodThread G u v u u) :
    IsBarbellGraph G := by
  have hC1_cyc : C1.walk.IsCycle := C1.hcyc rfl
  have hC1_nbrs : (walkNbrs C1.walk u).card = 2 := by
    rw [cycle_walkNbrs_card C1.walk hC1_cyc u]; simp [C1.walk.start_mem_support]
  have hsub_u : walkNbrs C1.walk u ⊆ G.neighborFinset u := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    exact C1.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
  have hrem_u : (G.neighborFinset u \ walkNbrs C1.walk u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_u,
        SimpleGraph.card_neighborFinset_eq_degree, hdegu, hC1_nbrs]
    omega
  obtain ⟨x3, hx3⟩ := hrem_u
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_walkNbrs_iff] at hx3
  obtain ⟨b3, P, hP1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx3.1
  have hP_first : s(u, P.walk.support[1]'(by have := P.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      C1.walk.edges := by rw [hP1]; exact hx3.2
  have ⟨hPC1_v, hPC1_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 C1 P hP_first
  have hb3 : b3 = v := by
    rcases P.hb with hb | hb
    · subst b3
      exfalso
      have hP_cyc : P.walk.IsCycle := P.hcyc rfl
      have hP_nbrs : (walkNbrs P.walk u).card = 2 := by
        rw [cycle_walkNbrs_card P.walk hP_cyc u]; simp [P.walk.start_mem_support]
      have hdisj : Disjoint (walkNbrs C1.walk u) (walkNbrs P.walk u) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [mem_walkNbrs_iff] at h1 h2; exact hPC1_e _ h2 h1
      have hsub_both : walkNbrs C1.walk u ∪ walkNbrs P.walk u ⊆ G.neighborFinset u := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · exact hsub_u h1
        · rw [SimpleGraph.mem_neighborFinset]
          exact P.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp h2)
      have hcard := Finset.card_le_card hsub_both
      rw [Finset.card_union_of_disjoint hdisj, hC1_nbrs, hP_nbrs,
          SimpleGraph.card_neighborFinset_eq_degree, hdegu] at hcard
      omega
    · exact hb
  subst b3
  have hP_path : P.walk.IsPath := P.hpath huv
  have hP_nbrs_v : (walkNbrs P.walk v).card = 1 := by
    rw [path_walkNbrs_card P.walk hP_path huv v]; simp [P.walk.end_mem_support]
  have hsub_v : walkNbrs P.walk v ⊆ G.neighborFinset v := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    exact P.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
  have hrem_v : (G.neighborFinset v \ walkNbrs P.walk v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_v,
        SimpleGraph.card_neighborFinset_eq_degree, hdegv, hP_nbrs_v]
    omega
  obtain ⟨y1, hy1⟩ := hrem_v
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_walkNbrs_iff] at hy1
  obtain ⟨b2, C2, hC2_1⟩ := exists_thread_from_nbr hdeg2 (Or.inr rfl) hy1.1
  have hv_not_C1 : v ∉ C1.walk.support := (goodThread_not_mem_other_end huv C1).1 rfl
  have hC2_not_C1 : s(v, C2.walk.support[1]'(by have := C2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      C1.walk.edges := fun he => hv_not_C1 (C1.walk.fst_mem_support_of_mem_edges he)
  have hC2_not_P : s(v, C2.walk.support[1]'(by have := C2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      P.walk.edges := by rw [hC2_1]; exact hy1.2
  have ⟨hC2C1_v, hC2C1_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 C1 C2 hC2_not_C1
  have ⟨hC2P_v, hC2P_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 P C2 hC2_not_P
  have hb2 : b2 = v := by
    rcases C2.hb with hb | hb
    · subst b2
      exfalso
      have hC2_path : C2.walk.IsPath := C2.hpath huv.symm
      have hC2_nbrs_u : (walkNbrs C2.walk u).card = 1 := by
        rw [path_walkNbrs_card C2.walk hC2_path huv.symm u]; simp [C2.walk.end_mem_support]
      have hP_nbrs_u : (walkNbrs P.walk u).card = 1 := by
        rw [path_walkNbrs_card P.walk hP_path huv u]; simp [P.walk.start_mem_support]
      have hsub_all : walkNbrs C1.walk u ∪ (walkNbrs P.walk u ∪ walkNbrs C2.walk u) ⊆ G.neighborFinset u := by
        intro x hx; simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with h1 | h2 | h3
        · exact C1.walk.adj_of_mem_edges h1
        · exact P.walk.adj_of_mem_edges h2
        · exact C2.walk.adj_of_mem_edges h3
      have hd1 : Disjoint (walkNbrs C1.walk u) (walkNbrs P.walk u ∪ walkNbrs C2.walk u) := by
        rw [Finset.disjoint_left]; intro x h1 h23
        rw [mem_walkNbrs_iff] at h1; simp only [Finset.mem_union, mem_walkNbrs_iff] at h23
        rcases h23 with h2 | h3
        · exact hPC1_e _ h2 h1
        · exact hC2C1_e _ h3 h1
      have hd23 : Disjoint (walkNbrs P.walk u) (walkNbrs C2.walk u) := by
        rw [Finset.disjoint_left]; intro x h2 h3
        rw [mem_walkNbrs_iff] at h2 h3; exact hC2P_e _ h3 h2
      have hcard := Finset.card_le_card hsub_all
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
          hC1_nbrs, hP_nbrs_u, hC2_nbrs_u, SimpleGraph.card_neighborFinset_eq_degree, hdegu] at hcard
      omega
    · exact hb
  subst b2
  have hC2_cyc : C2.walk.IsCycle := C2.hcyc rfl
  have hu_not_C2 : u ∉ C2.walk.support := (goodThread_not_mem_other_end huv C2).2 rfl
  have hC1_C2_disj : ∀ w, w ∈ C1.walk.support → w ∉ C2.walk.support := by
    intro w hw1 hw2
    rcases hC2C1_v w hw2 hw1 with rfl | rfl
    · exact hu_not_C2 hw2
    · exact hv_not_C1 hw1
  have hu_cov : (walkNbrs C1.walk u).card + (walkNbrs C2.walk u).card + (walkNbrs P.walk u).card = 3 := by
    rw [hC1_nbrs, cycle_walkNbrs_card C2.walk hC2_cyc u, path_walkNbrs_card P.walk hP_path huv u]
    simp [hu_not_C2, P.walk.start_mem_support]
  have hv_cov : (walkNbrs C1.walk v).card + (walkNbrs C2.walk v).card + (walkNbrs P.walk v).card = 3 := by
    rw [cycle_walkNbrs_card C1.walk hC1_cyc v, cycle_walkNbrs_card C2.walk hC2_cyc v, hP_nbrs_v]
    simp [hv_not_C1, C2.walk.start_mem_support]
  have ⟨hverts, hedges⟩ := three_threads_cover hconn hdegu hdegv hdeg2 C1 C2 P
    (fun e h1 h2 => hC2C1_e e h2 h1) (fun e h1 h2 => hPC1_e e h2 h1) hC2P_e
    hu_cov hv_cov (Or.inl C1.walk.start_mem_support)
  refine ⟨u, v, C1.walk, C2.walk, P.walk, hC1_cyc, hC2_cyc, hP_path, hC1_C2_disj, ?_, ?_, hverts, hedges⟩
  · intro w hwP hw1
    rcases hPC1_v w hwP hw1 with rfl | rfl
    · rfl
    · exact False.elim (hv_not_C1 hw1)
  · intro w hwP hw2
    rcases hC2P_v w hw2 hwP with rfl | rfl
    · exact False.elim (hu_not_C2 hw2)
    · rfl

private lemma forward_classification {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ ConnClass n (n + 1)) (hdeg23 : ∀ w : Fin n, G.degree w = 2 ∨ G.degree w = 3) :
    IsThetaGraph G ∨ IsBarbellGraph G := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← edgeSet_ncard_eq, hG.2] at hsum
  let S3 : Finset (Fin n) := Finset.univ.filter fun w => G.degree w = 3
  have hS3_card : S3.card = 2 := by
    have hval : ∀ w : Fin n, G.degree w = if G.degree w = 3 then 3 else 2 := by
      intro w
      rcases hdeg23 w with h2 | h3
      · simp [h2]
      · simp [h3]
    have hsplit : ∑ w : Fin n, G.degree w = S3.card * 3 + (Finset.univ.filter fun w => ¬ G.degree w = 3).card * 2 := by
      conv_lhs => arg 2; ext w; rw [hval w]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun w : Fin n => G.degree w = 3)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change S3.card + (Finset.univ.filter fun w : Fin n => ¬ G.degree w = 3).card = n at htot
    omega
  obtain ⟨u, v, huv, hS3_eq⟩ := Finset.card_eq_two.mp hS3_card
  have hdegu : G.degree u = 3 := by
    have : u ∈ S3 := by rw [hS3_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hdegv : G.degree v = 3 := by
    have : v ∈ S3 := by rw [hS3_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2 := by
    intro w hwu hwv
    have hnot : w ∉ S3 := by rw [hS3_eq]; simp [hwu, hwv]
    have hne3 : G.degree w ≠ 3 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases hdeg23 w with h2 | h3
    · exact h2
    · exact False.elim (hne3 h3)
  -- Pick the 3 distinct neighbors of u
  have hcard_u : (G.neighborFinset u).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdegu]
  obtain ⟨x1, hx1_mem⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by omega)
  have hx1 : G.Adj u x1 := (SimpleGraph.mem_neighborFinset G u x1).mp hx1_mem
  obtain ⟨b1, T1, hT1_1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx1
  rcases T1.hb with hb1 | hb1
  · subst b1; exact Or.inr (barbell_from_cycle_at_u hG.1 huv hdegu hdegv hdeg2 T1)
  · subst b1 -- T1 goes from u to v
    have hT1_path : T1.walk.IsPath := T1.hpath huv
    have hT1_nbrs_u : (walkNbrs T1.walk u).card = 1 := by
      rw [path_walkNbrs_card T1.walk hT1_path huv u]; simp [T1.walk.start_mem_support]
    have hsub1 : walkNbrs T1.walk u ⊆ G.neighborFinset u := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset]
      exact T1.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
    have hrem1 : (G.neighborFinset u \ walkNbrs T1.walk u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1, hcard_u, hT1_nbrs_u]
      omega
    obtain ⟨x2, hx2⟩ := hrem1
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_walkNbrs_iff] at hx2
    obtain ⟨b2, T2, hT2_1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx2.1
    rcases T2.hb with hb2 | hb2
    · subst b2; exact Or.inr (barbell_from_cycle_at_u hG.1 huv hdegu hdegv hdeg2 T2)
    · subst b2 -- Both T1 and T2 go from u to v
      have hT2_path : T2.walk.IsPath := T2.hpath huv
      have hT2_first : s(u, T2.walk.support[1]'(by have := T2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
          T1.walk.edges := by rw [hT2_1]; exact hx2.2
      have ⟨h21_v, h21_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 T1 T2 hT2_first
      have hT2_nbrs_u : (walkNbrs T2.walk u).card = 1 := by
        rw [path_walkNbrs_card T2.walk hT2_path huv u]; simp [T2.walk.start_mem_support]
      have hdisj12_u : Disjoint (walkNbrs T1.walk u) (walkNbrs T2.walk u) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [mem_walkNbrs_iff] at h1 h2; exact h21_e _ h2 h1
      have hsub12 : walkNbrs T1.walk u ∪ walkNbrs T2.walk u ⊆ G.neighborFinset u := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · exact hsub1 h1
        · rw [SimpleGraph.mem_neighborFinset]
          exact T2.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp h2)
      have hrem2 : (G.neighborFinset u \ (walkNbrs T1.walk u ∪ walkNbrs T2.walk u)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub12,
            Finset.card_union_of_disjoint hdisj12_u, hcard_u, hT1_nbrs_u, hT2_nbrs_u]
        omega
      obtain ⟨x3, hx3⟩ := hrem2
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_union,
          mem_walkNbrs_iff, mem_walkNbrs_iff] at hx3
      obtain ⟨b3, T3, hT3_1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx3.1
      rcases T3.hb with hb3 | hb3
      · subst b3; exact Or.inr (barbell_from_cycle_at_u hG.1 huv hdegu hdegv hdeg2 T3)
      · subst b3 -- All three T1, T2, T3 go from u to v -> IsThetaGraph G!
        have hT3_path : T3.walk.IsPath := T3.hpath huv
        have hT3_f1 : s(u, T3.walk.support[1]'(by have := T3.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
            T1.walk.edges := by rw [hT3_1]; exact fun h => hx3.2 (Or.inl h)
        have hT3_f2 : s(u, T3.walk.support[1]'(by have := T3.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
            T2.walk.edges := by rw [hT3_1]; exact fun h => hx3.2 (Or.inr h)
        have ⟨h31_v, h31_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 T1 T3 hT3_f1
        have ⟨h32_v, h32_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 T2 T3 hT3_f2
        have hT3_nbrs_u : (walkNbrs T3.walk u).card = 1 := by
          rw [path_walkNbrs_card T3.walk hT3_path huv u]; simp [T3.walk.start_mem_support]
        have hu_cov : (walkNbrs T1.walk u).card + (walkNbrs T2.walk u).card + (walkNbrs T3.walk u).card = 3 := by
          omega
        have hv_cov : (walkNbrs T1.walk v).card + (walkNbrs T2.walk v).card + (walkNbrs T3.walk v).card = 3 := by
          rw [path_walkNbrs_card T1.walk hT1_path huv v,
              path_walkNbrs_card T2.walk hT2_path huv v,
              path_walkNbrs_card T3.walk hT3_path huv v]
          simp [T1.walk.end_mem_support, T2.walk.end_mem_support, T3.walk.end_mem_support]
        have ⟨hverts, hedges⟩ := three_threads_cover hG.1 hdegu hdegv hdeg2 T1 T2 T3
          (fun e h1 h2 => h21_e e h2 h1) (fun e h1 h3 => h31_e e h3 h1) (fun e h2 h3 => h32_e e h3 h2)
          hu_cov hv_cov (Or.inl T1.walk.start_mem_support)
        left
        refine ⟨u, v, T1.walk, T2.walk, T3.walk, ?_, hverts, hedges⟩
        exact ⟨huv, hT1_path, hT2_path, hT3_path,
          fun w h1 h2 => h21_v w h2 h1,
          fun w h1 h3 => h31_v w h3 h1,
          fun w h2 h3 => h32_v w h3 h2,
          fun e h1 h2 => h21_e e h2 h1,
          fun e h1 h3 => h31_e e h3 h1,
          fun e h2 h3 => h32_e e h3 h2⟩

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1)) :
    n + 4 ≤ numShocks2 G ∧ (numShocks2 G = n + 4 ↔ IsThetaGraph G ∨ IsBarbellGraph G) := by
  have ⟨hge, hiff⟩ := hand2_degree_iff G hG
  refine ⟨hge, hiff.trans ?_⟩
  constructor
  · exact forward_classification G hG
  · rintro (hT | hB)
    · exact degrees_of_theta G hT
    · exact degrees_of_barbell G hB
