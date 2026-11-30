-- Prove2me | Definitions.hex_3b.hex_b9.Def_EvenCycleListing723_RAM_M_GlobalRounds
-- name    : EvenCycleListing723_RAM_M_GlobalRounds
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:51:36.330034+00:00
-- url     : https://prove2.me/theorems/3bb922e3-faa4-414b-ac37-212d865baba7
-- title:
--   The program's rounds and the partition of cycles
-- statement:
--   The program's rounds coincide with the mission's `rounds`, and the cycles through the roots of the successive rounds partition all cycle copies.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_6d.hex_a4.Def_EvenCycleListing723_RAM_MathSpec

set_option autoImplicit false

/-!
# Rounds: `T_roundsEq` and `T_partition`
-/

namespace ECL
open EvenCycleListing723.Main M

section glb_rounds
variable {n : ℕ}

theorem glb_chooseRoot_spec (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n)
    (h : chooseRoot G A = some u) :
    u ∈ A ∧ ∀ v ∈ A, (neighbors G A v).card ≤ (neighbors G A u).card := by
  unfold chooseRoot at h
  set d : Fin n → ℕ := fun x => (neighbors G A x).card with hd
  set r : Fin n → Fin n → Bool := fun u v =>
    if (neighbors G A u).card = (neighbors G A v).card then decide (u ≤ v)
    else decide ((neighbors G A v).card ≤ (neighbors G A u).card) with hr
  have hr' : ∀ a b, r a b = true ↔ (d b < d a ∨ (d a = d b ∧ a ≤ b)) := by
    intro a b
    simp only [hr, hd]
    split_ifs with h1
    · simp only [decide_eq_true_eq]; omega
    · simp only [decide_eq_true_eq]; omega
  have htrans : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    intro a b c h1 h2
    rw [hr'] at h1 h2 ⊢
    rw [Fin.le_def] at *
    omega
  have htot : ∀ a b, (r a b || r b a) = true := by
    intro a b
    rw [Bool.or_eq_true, hr', hr']
    rw [Fin.le_def, Fin.le_def]
    omega
  have hsorted := List.pairwise_mergeSort htrans htot A.toList
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp h
  have hmem : ∀ x, x ∈ A ↔ x ∈ u :: t := by
    intro x
    rw [← ht, List.mem_mergeSort, Finset.mem_toList]
  refine ⟨(hmem u).2 (List.mem_cons_self), ?_⟩
  intro v hv
  rcases List.mem_cons.mp ((hmem v).1 hv) with rfl | hvt
  · exact le_rfl
  · rw [ht] at hsorted
    have := (List.pairwise_cons.mp hsorted).1 v hvt
    rw [hr'] at this
    show d v ≤ d u
    omega

theorem glb_chooseRoot_none (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hc : chooseRoot G A = none) : A = ∅ := by
  unfold chooseRoot at hc
  rw [List.head?_eq_none_iff] at hc
  have hp := List.mergeSort_perm A.toList (fun u v =>
    if (neighbors G A u).card = (neighbors G A v).card then decide (u ≤ v)
    else decide ((neighbors G A v).card ≤ (neighbors G A u).card))
  rw [hc] at hp
  have := hp.symm.eq_nil
  exact Finset.toList_eq_nil.mp this

theorem glb_roundsAux_eq (G : SimpleGraph (Fin n)) (f : ℕ) (A : Finset (Fin n)) :
    roundsAux G f A = roundsFrom G f A := by
  induction f generalizing A with
  | zero => rfl
  | succ f ih =>
    rw [roundsAux, roundsFrom]
    rcases hc : chooseRoot G A with _ | u
    · have : ¬ rootVal G A < n := by
        unfold rootVal; rw [hc]; simp
      rw [dif_neg this]
    · simp only
      by_cases hdeg : (neighbors G A u).card ≤ 1
      · have : ¬ rootVal G A < n := by
          unfold rootVal; rw [hc]; simp only; rw [if_neg (by omega)]; simp
        rw [if_pos hdeg, dif_neg this]
      · have hv : rootVal G A = u.val := by
          unfold rootVal; rw [hc]; simp only; rw [if_pos (by omega)]
        have hlt : rootVal G A < n := by rw [hv]; exact u.isLt
        rw [if_neg hdeg, dif_pos hlt]
        have hu : (⟨rootVal G A, hlt⟩ : Fin n) = u := Fin.ext hv
        rw [hu, ih]

theorem T_roundsEq_ok {n : ℕ} (G : SimpleGraph (Fin n)) : T_roundsEq G :=
  glb_roundsAux_eq G n Finset.univ

/-! ## Partition -/

theorem glb_mem_neighbors {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {u v : Fin n} :
    v ∈ neighbors G A u ↔ v ∈ A ∧ G.Adj u v := by
  unfold neighbors; simp

/-- A cycle sequence of length `≥ 3` with all vertices alive has a vertex of current degree `≥ 2`. -/
theorem glb_cycle_deg (G : SimpleGraph (Fin n)) (kk : ℕ) (hk : 2 ≤ kk) (A : Finset (Fin n))
    (xs : List (Fin n)) (hxs : cycleSequence G kk xs) (hA : ∀ v ∈ xs, v ∈ A) :
    ∃ b ∈ A, 2 ≤ (neighbors G A b).card := by
  obtain ⟨hlen, hnd, hadj⟩ := hxs
  match xs, hlen, hnd, hadj, hA with
  | a :: b :: c :: rest, _, hnd, hadj, hA =>
    have hab : G.Adj a b := hadj (a, b) (by simp [List.rotate_cons_succ])
    have hbc : G.Adj b c := hadj (b, c) (by simp [List.rotate_cons_succ])
    have hac : a ≠ c := by
      intro h; subst h; simp at hnd
    refine ⟨b, hA b (by simp), ?_⟩
    have hsub : ({a, c} : Finset (Fin n)) ⊆ neighbors G A b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact glb_mem_neighbors.2 ⟨hA _ (by simp), hab.symm⟩
      · exact glb_mem_neighbors.2 ⟨hA _ (by simp), hbc⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hac] at this
    exact this
  | [], h, _, _, _ => simp at h; omega
  | [_], h, _, _, _ => simp at h; omega
  | [_, _], h, _, _, _ => simp at h; omega

theorem glb_cycle_nonempty (G : SimpleGraph (Fin n)) (kk : ℕ) (hk : 2 ≤ kk)
    (xs : List (Fin n)) (hxs : cycleSequence G kk xs) : ∃ v, v ∈ xs := by
  obtain ⟨hlen, -, -⟩ := hxs
  match xs, hlen with
  | [], h => simp at h; omega
  | a :: _, _ => exact ⟨a, by simp⟩

theorem glb_mem_cycAll (G : SimpleGraph (Fin n)) (kk : ℕ) (xs : List (Fin n))
    (h : xs ∈ cycAll G kk) : cycleSequence G kk xs := by
  classical
  unfold cycAll at h
  rw [Finset.mem_filter] at h
  convert h.2.1

/-- The cycles with all vertices alive. -/
noncomputable def glb_alive (G : SimpleGraph (Fin n)) (kk : ℕ) (A : Finset (Fin n)) :
    Finset (List (Fin n)) := by
  classical
  exact (cycAll G kk).filter fun xs => ∀ v ∈ xs, v ∈ A

theorem glb_alive_empty (G : SimpleGraph (Fin n)) (kk : ℕ) (hk : 2 ≤ kk) (A : Finset (Fin n))
    (h : ∀ b ∈ A, (neighbors G A b).card ≤ 1) : glb_alive G kk A = ∅ := by
  classical
  unfold glb_alive
  rw [Finset.filter_eq_empty_iff]
  intro xs hxs hA
  obtain ⟨b, hb, h2⟩ := glb_cycle_deg G kk hk A xs (glb_mem_cycAll G kk xs hxs) hA
  have := h b hb
  omega

theorem glb_alive_split (G : SimpleGraph (Fin n)) (kk : ℕ) (A : Finset (Fin n)) (u : Fin n) :
    (glb_alive G kk A).val = (cycR G kk A u).val + (glb_alive G kk (A.erase u)).val := by
  classical
  have h := Multiset.filter_add_not (fun xs : List (Fin n) => u ∈ xs) (glb_alive G kk A).val
  rw [← h]
  congr 1
  · unfold glb_alive cycR
    simp only [Finset.filter_val, Multiset.filter_filter]
  · unfold glb_alive
    simp only [Finset.filter_val, Multiset.filter_filter]
    apply Multiset.filter_congr
    intro xs _
    constructor
    · rintro ⟨h2, h1⟩ v hv
      exact Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hv), h1 v hv⟩
    · intro h1
      refine ⟨fun hu => ?_, fun v hv => (Finset.mem_erase.1 (h1 v hv)).2⟩
      exact (Finset.mem_erase.1 (h1 u hu)).1 rfl

theorem glb_partition_aux (G : SimpleGraph (Fin n)) (kk : ℕ) (hk : 2 ≤ kk) (f : ℕ)
    (A : Finset (Fin n)) (hA : A.card ≤ f) :
    ((roundsAux G f A).map fun au => (cycR G kk au.1 au.2).val).sum = (glb_alive G kk A).val := by
  induction f generalizing A with
  | zero =>
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    rw [roundsAux, glb_alive_empty G kk hk ∅ (by simp)]
    rfl
  | succ f ih =>
    rw [roundsAux]
    rcases hc : chooseRoot G A with _ | u
    · have hA0 := glb_chooseRoot_none G A hc
      subst hA0
      rw [glb_alive_empty G kk hk ∅ (by simp)]
      rfl
    · obtain ⟨huA, hmax⟩ := glb_chooseRoot_spec G A u hc
      simp only
      by_cases hdeg : (neighbors G A u).card ≤ 1
      · rw [if_pos hdeg, glb_alive_empty G kk hk A (fun b hb => (hmax b hb).trans hdeg)]
        rfl
      · rw [if_neg hdeg, List.map_cons, List.sum_cons, glb_alive_split G kk A u]
        congr 1
        apply ih
        rw [Finset.card_erase_of_mem huA]
        omega

theorem T_partition_ok {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ) : T_partition G kk := by
  classical
  intro hk
  unfold rounds
  rw [glb_partition_aux G kk hk n Finset.univ (by simp)]
  unfold glb_alive
  congr 1
  exact Finset.filter_true_of_mem (fun xs _ v _ => Finset.mem_univ v)

end glb_rounds

end ECL


