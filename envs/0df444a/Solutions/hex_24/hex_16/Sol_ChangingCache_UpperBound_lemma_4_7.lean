-- Prove2me | solution 1 for ChangingCache.UpperBound.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:17:45.8428+00:00
-- url     : https://prove2.me/submissions/d0fed571-a8e5-4295-94b3-18e351bf42d7

import Mathlib
import Definitions.hex_d1.hex_4f.Def_ChangingCache_UpperBound_NormalForm
import Theorems.hex_48.hex_bc.Thm_ChangingCache_UpperBound_observation_3_1
import Theorems.hex_88.hex_1a.Thm_ChangingCache_UpperBound_lru_stack_property

open ChangingCache.UpperBound

namespace L47Aux

variable {α : Type*} [DecidableEq α]

theorem lruRun_succ (C : ℕ → ℕ) (σ : List α) (k : ℕ) (hk : k < σ.length) :
    lruRun C (σ.take (k + 1)) = lruStep C (lruRun C (σ.take k)) σ[k] := by
  unfold lruRun
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

theorem misses_step (C : ℕ → ℕ) (st : LRUState α) (p : α) :
    (lruStep C st p).misses = st.misses + if p ∈ st.cache then 0 else 1 := by
  unfold lruStep; split_ifs <;> simp

theorem mem_cache_iff (C : ℕ → ℕ) (τ : List α) (x : α) :
    x ∈ (lruRun C τ).cache ↔
      x ∈ τ ∧ (lruRun C τ).stack.idxOf x < lruOccupancy C (lruRun C τ).misses := by
  obtain ⟨_, hc, hmem⟩ := lru_stack_property C τ
  rw [hc]
  constructor
  · intro h
    have hx : x ∈ (lruRun C τ).stack := List.mem_of_mem_take h
    exact ⟨(hmem x).mp hx, (List.mem_take_iff_idxOf_lt hx).mp h⟩
  · rintro ⟨h1, h2⟩
    exact (List.mem_take_iff_idxOf_lt ((hmem x).mpr h1)).mpr h2

theorem stack_foldl (C C' : ℕ → ℕ) (σ : List α) (st st' : LRUState α)
    (h : st.stack = st'.stack) :
    (σ.foldl (lruStep C) st).stack = (σ.foldl (lruStep C') st').stack := by
  induction σ generalizing st st' with
  | nil => exact h
  | cons p σ ih =>
    apply ih
    have e1 : (lruStep C st p).stack = p :: st.stack.erase p := by
      unfold lruStep; split_ifs <;> rfl
    have e2 : (lruStep C' st' p).stack = p :: st'.stack.erase p := by
      unfold lruStep; split_ifs <;> rfl
    rw [e1, e2, h]

theorem stack_indep (C C' : ℕ → ℕ) (σ : List α) : (lruRun C σ).stack = (lruRun C' σ).stack :=
  stack_foldl C C' σ _ _ rfl

theorem occ_mono (C C' : ℕ → ℕ) (h : ∀ k, C' k ≤ C k) :
    ∀ k, lruOccupancy C' k ≤ lruOccupancy C k := by
  intro k
  induction k with
  | zero => simp [lruOccupancy]
  | succ k ih =>
    simp only [lruOccupancy]
    exact min_le_min (h _) (by omega)

theorem lru_misses (C : ℕ → ℕ) (σ : List α) (h1 : LRUAlwaysMisses C σ) :
    ∀ k ≤ σ.length, (lruRun C (σ.take k)).misses = k := by
  intro k
  induction k with
  | zero => intro _; simp [lruRun]
  | succ k ih =>
    intro hk
    have hk' : k < σ.length := by omega
    rw [lruRun_succ C σ k hk', misses_step, if_neg (h1 k hk'), ih (by omega)]

theorem r1_mono (C C' : ℕ → ℕ) (h : ∀ k, C' k ≤ C k) (σ : List α)
    (hR : LRUAlwaysMisses C σ) : LRUAlwaysMisses C' σ := by
  have key : ∀ i (hi : i < σ.length), (lruRun C' (σ.take i)).misses = i →
      σ[i] ∉ (lruRun C' (σ.take i)).cache := by
    intro i hi hmi hc
    rw [mem_cache_iff, hmi, stack_indep C' C] at hc
    apply hR i hi
    rw [mem_cache_iff, lru_misses C σ hR i hi.le]
    exact ⟨hc.1, lt_of_lt_of_le hc.2 (occ_mono C C' h i)⟩
  have hm : ∀ i ≤ σ.length, (lruRun C' (σ.take i)).misses = i := by
    intro i
    induction i with
    | zero => intro _; simp [lruRun]
    | succ i ih =>
      intro hi
      have hi' : i < σ.length := by omega
      rw [lruRun_succ C' σ i hi', misses_step, if_neg (key i hi' (ih hi'.le)), ih hi'.le]
  intro i hi
  exact key i hi (hm i hi.le)

theorem policyMisses_succ (σ : List α) (S : ℕ → Finset α) (k : ℕ) :
    policyMisses σ S (k + 1) = policyMisses σ S k + if missB σ S k then 1 else 0 := by
  cases h : missB σ S k <;> simp [policyMisses, List.range_succ, List.filter_append, h]

theorem policyMisses_mono (σ : List α) (S : ℕ → Finset α) {a b : ℕ} (hab : a ≤ b) :
    policyMisses σ S a ≤ policyMisses σ S b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [policyMisses_succ]
    omega

theorem missB_iff (σ : List α) (T : ℕ → Finset α) {i : ℕ} (hi : i < σ.length) :
    missB σ T i = true ↔ σ[i] ∉ T i := by
  unfold missB
  rw [List.getElem?_eq_getElem hi]
  simp

theorem getElem_mem_take (σ : List α) {i' i : ℕ} (h : i' < i) (hi : i ≤ σ.length) :
    σ[i'] ∈ σ.take i := by
  have hlt : i' < (σ.take i).length := by rw [List.length_take]; omega
  have : (σ.take i)[i'] = σ[i'] := List.getElem_take
  rw [← this]
  exact List.getElem_mem _

theorem mem_loadedIn (σ : List α) (S : ℕ → Finset α) (r' u : ℕ) (x : α) :
    x ∈ loadedIn σ S r' u ↔
      ∃ i, r' ≤ i ∧ i < u ∧ missB σ S i = true ∧ σ[i]? = some x := by
  unfold loadedIn
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.mem_range] at hi
    split_ifs at h with hc
    exact ⟨i, hc.1, hi, hc.2, h⟩
  · rintro ⟨i, h1, h2, h3, h4⟩
    exact ⟨i, List.mem_range.2 h2, by rw [if_pos ⟨h1, h3⟩]; exact h4⟩

theorem loadedIn_card (σ : List α) (S : ℕ → Finset α) (hcold : AllMissesCold σ S) (r' : ℕ) :
    ∀ u, r' ≤ u → u ≤ σ.length →
      (loadedIn σ S r' u).card + policyMisses σ S r' = policyMisses σ S u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro _
    have : loadedIn σ S r' r' = ∅ := by
      ext x
      rw [mem_loadedIn]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨i, h1, h2, _⟩
      omega
    rw [this]
    simp
  | succ u hu ih =>
    intro hlen
    have hu' : u < σ.length := by omega
    have ih := ih (by omega)
    rw [policyMisses_succ]
    by_cases hmiss : missB σ S u = true
    · have heq : loadedIn σ S r' (u + 1) = insert σ[u] (loadedIn σ S r' u) := by
        ext x
        rw [Finset.mem_insert, mem_loadedIn, mem_loadedIn]
        constructor
        · rintro ⟨i, h1, h2, h3, h4⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact Or.inr ⟨i, h1, h, h3, h4⟩
          · subst h
            rw [List.getElem?_eq_getElem hu', Option.some.injEq] at h4
            exact Or.inl h4.symm
        · rintro (h | ⟨i, h1, h2, h3, h4⟩)
          · exact ⟨u, hu, by omega, hmiss, by rw [h, List.getElem?_eq_getElem hu']⟩
          · exact ⟨i, h1, by omega, h3, h4⟩
      have hnot : σ[u] ∉ loadedIn σ S r' u := by
        rw [mem_loadedIn]
        rintro ⟨i, _, h2, _, h4⟩
        obtain ⟨_, hc⟩ := hcold u hu' hmiss
        have hi : i < σ.length := by omega
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h4
        apply hc
        rw [← h4]
        exact getElem_mem_take σ h2 (le_of_lt hu')
      rw [heq, Finset.card_insert_of_notMem hnot, if_pos hmiss]
      omega
    · have heq : loadedIn σ S r' (u + 1) = loadedIn σ S r' u := by
        ext x
        rw [mem_loadedIn, mem_loadedIn]
        constructor
        · rintro ⟨i, h1, h2, h3, h4⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
          · exact ⟨i, h1, h, h3, h4⟩
          · subst h; exact absurd h3 hmiss
        · rintro ⟨i, h1, h2, h3, h4⟩
          exact ⟨i, h1, by omega, h3, h4⟩
      rw [heq, if_neg hmiss]
      omega

theorem loadedIn_sub_take (σ : List α) (S : ℕ → Finset α) (u : ℕ) (hu : u ≤ σ.length) (x : α)
    (hx : x ∈ loadedIn σ S 0 u) : x ∈ σ.take u := by
  rw [mem_loadedIn] at hx
  obtain ⟨i, _, h2, _, h4⟩ := hx
  have hi : i < σ.length := by omega
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h4
  rw [← h4]
  exact getElem_mem_take σ h2 hu

/-- The `k`-th entry of `missIndices` is the request of the `(k+1)`-th miss. -/
theorem missIndices_get (σ : List α) (S : ℕ → Finset α) (i : ℕ) (hi : i < σ.length)
    (hm : missB σ S i = true) :
    ∃ h : policyMisses σ S i < (missIndices σ S).length,
      (missIndices σ S)[policyMisses σ S i] = i := by
  have hsplit : missIndices σ S =
      (List.range i).filter (missB σ S) ++ i ::
        ((List.range (σ.length - (i + 1))).map (i + 1 + ·)).filter (missB σ S) := by
    unfold missIndices
    rw [show σ.length = (i + 1) + (σ.length - (i + 1)) by omega, List.range_add,
      List.range_succ, List.filter_append, List.filter_append]
    simp [hm, show i + 1 + (σ.length - (i + 1)) - (i + 1) = σ.length - (i + 1) by omega]
  have hlen : policyMisses σ S i = ((List.range i).filter (missB σ S)).length := rfl
  have hlt : policyMisses σ S i < (missIndices σ S).length := by
    rw [hsplit, hlen]; simp
  refine ⟨hlt, ?_⟩
  simp only [hsplit, hlen]
  rw [List.getElem_append_right (le_refl _)]
  simp

theorem missIndices_nodup (σ : List α) (S : ℕ → Finset α) : (missIndices σ S).Nodup :=
  List.nodup_range.filter _

theorem mem_missIndices (σ : List α) (S : ℕ → Finset α) (t : ℕ) :
    t ∈ missIndices σ S ↔ t < σ.length ∧ missB σ S t = true := by
  unfold missIndices
  simp

/-- Every `j` with `1 ≤ j ≤ F` is the miss count just after some miss. -/
theorem exists_miss (σ : List α) (S : ℕ → Finset α) (j : ℕ) (hj1 : 1 ≤ j)
    (hjF : j ≤ policyMisses σ S σ.length) :
    ∃ t, t < σ.length ∧ missB σ S t = true ∧ policyMisses σ S t = j - 1 ∧
      (missIndices σ S).getD (j - 1) 0 = t := by
  have hlenF : (missIndices σ S).length = policyMisses σ S σ.length := rfl
  have hj' : j - 1 < (missIndices σ S).length := by omega
  set t := (missIndices σ S)[j - 1] with ht
  have htm : t ∈ missIndices σ S := List.getElem_mem _
  rw [mem_missIndices] at htm
  obtain ⟨hlt, heq⟩ := missIndices_get σ S t htm.1 htm.2
  have hidx : policyMisses σ S t = j - 1 := by
    have := (missIndices_nodup σ S).getElem_inj_iff.mp (heq.trans ht)
    exact this
  refine ⟨t, htm.1, htm.2, hidx, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  rfl

theorem tp_zero (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) : tightProfile m σ S 0 = 1 := by
  simp [tightProfile]

theorem tp_mid (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (j : ℕ) (hj1 : 1 ≤ j)
    (hjF : j ≤ policyMisses σ S σ.length) :
    tightProfile m σ S j = 1 + (loadedIn σ S 0 ((missIndices σ S).getD (j - 1) 0) ∩
      (σ.drop ((missIndices σ S).getD (j - 1) 0 + 1)).toFinset).card := by
  simp only [tightProfile]
  rw [if_neg (by omega), if_pos hjF]

theorem tp_big (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (j : ℕ)
    (hjF : policyMisses σ S σ.length < j) :
    tightProfile m σ S j = min (m j) (tightProfile m σ S (policyMisses σ S σ.length)) := by
  by_cases hF : policyMisses σ S σ.length = 0
  · simp only [tightProfile]
    rw [if_neg (by omega), if_neg (by omega)]
    simp [hF]
  · rw [tp_mid m σ S _ (by omega) le_rfl]
    simp only [tightProfile]
    rw [if_neg (by omega), if_neg (by omega), if_neg hF]

theorem mem_drop_mono (σ : List α) {a b : ℕ} (hab : a ≤ b) (x : α) (h : x ∈ σ.drop b) :
    x ∈ σ.drop a := by
  have : σ.drop b = (σ.drop a).drop (b - a) := by rw [List.drop_drop]; congr 1; omega
  rw [this] at h
  exact List.mem_of_mem_drop h

theorem held_eq (σ : List α) (S : ℕ → Finset α) (heager : DiscardsEagerly σ S)
    (hR2 : AllMissesCold σ S) (t : ℕ) (ht : t < σ.length) (hmiss : missB σ S t = true) :
    loadedIn σ S 0 t ∩ (σ.drop (t + 1)).toFinset = S t := by
  rw [heager t ht.le, List.drop_eq_getElem_cons ht, List.toFinset_cons]
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exfalso
      obtain ⟨_, hc⟩ := hR2 t ht hmiss
      subst h2
      exact hc (loadedIn_sub_take σ S t ht.le _ h1)
    · exact ⟨h1, h2⟩

theorem tp_miss (m : ℕ → ℕ) (σ : List α) (S : ℕ → Finset α) (heager : DiscardsEagerly σ S)
    (hR2 : AllMissesCold σ S) (t : ℕ) (ht : t < σ.length) (hmiss : missB σ S t = true) :
    tightProfile m σ S (policyMisses σ S t + 1) = (S t).card + 1 := by
  have hF : policyMisses σ S t + 1 ≤ policyMisses σ S σ.length := by
    have h1 := policyMisses_mono σ S (show t + 1 ≤ σ.length by omega)
    rw [policyMisses_succ, if_pos hmiss] at h1
    exact h1
  rw [tp_mid m σ S _ (by omega) hF, Nat.add_sub_cancel]
  obtain ⟨hlt, heq⟩ := missIndices_get σ S t ht hmiss
  have hgd : (missIndices σ S).getD (policyMisses σ S t) 0 = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, heq]
    rfl
  rw [hgd, held_eq σ S heager hR2 t ht hmiss]
  omega

theorem card_le_pm (σ : List α) (S : ℕ → Finset α) (heager : DiscardsEagerly σ S)
    (hR2 : AllMissesCold σ S) (t : ℕ) (ht : t ≤ σ.length) :
    (S t).card ≤ policyMisses σ S t := by
  have h1 := loadedIn_card σ S hR2 0 t (Nat.zero_le _) ht
  have h0 : policyMisses σ S 0 = 0 := by simp [policyMisses]
  rw [h0] at h1
  rw [← h1, heager t ht]
  exact Finset.card_le_card Finset.inter_subset_left

end L47Aux

open L47Aux in
theorem solution {α : Type*} [DecidableEq α] (a : ℕ) (s : ℝ) (hs : 1 ≤ s) (m : ℕ → ℕ)
    (hm : IsMemoryProfile m) (σ : List α) (S : ℕ → Finset α) (hopt : IsOptimal m σ S)
    (hR1 : LRUAlwaysMisses (augCap a s m) σ) (hR2 : AllMissesCold σ S)
    (heager : DiscardsEagerly σ S) :
    IsMemoryProfile (tightProfile m σ S) ∧
      (∀ j, tightProfile m σ S j ≤ m j) ∧
      IsLegal (tightProfile m σ S) σ S ∧
      IsReduced a s (tightProfile m σ S) σ S := by
  have hlegal := hopt.1
  have hmid : ∀ j, 1 ≤ j → j ≤ (policyMisses σ S σ.length) → ∃ t, t < σ.length ∧ missB σ S t = true ∧
      policyMisses σ S t = j - 1 ∧ (tightProfile m σ S) j = (S t).card + 1 := by
    intro j hj1 hjF
    obtain ⟨t, ht, hmiss, hpm, _⟩ := exists_miss σ S j hj1 hjF
    refine ⟨t, ht, hmiss, hpm, ?_⟩
    have := tp_miss m σ S heager hR2 t ht hmiss
    rw [hpm, show j - 1 + 1 = j by omega] at this
    exact this
  have hR3 : ∀ i < σ.length, missB σ S i = true → (S i).card + 1 = (tightProfile m σ S) (policyMisses σ S i + 1) :=
    fun i hi hmiss => (tp_miss m σ S heager hR2 i hi hmiss).symm
  have hposF : ∀ j ≤ (policyMisses σ S σ.length), 1 ≤ (tightProfile m σ S) j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [tp_zero]
    · obtain ⟨t, _, _, _, he⟩ := hmid j h0 hj
      omega
  have hpos : ∀ j, 1 ≤ (tightProfile m σ S) j := by
    intro j
    by_cases hj : j ≤ (policyMisses σ S σ.length)
    · exact hposF j hj
    · rw [tp_big m σ S j (by omega)]
      exact le_min (hm.1 j) (hposF (policyMisses σ S σ.length) le_rfl)
  have hle : ∀ j, (tightProfile m σ S) j ≤ m j := by
    intro j
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [tp_zero]; exact hm.1 0
    by_cases hj : j ≤ (policyMisses σ S σ.length)
    · obtain ⟨t, ht, hmiss, hpm, he⟩ := hmid j h0 hj
      rw [he]
      have := (hlegal.2 t ht).2 ((missB_iff σ S ht).mp hmiss)
      rw [hpm, show j - 1 + 1 = j by omega] at this
      exact this
    · rw [tp_big m σ S j (by omega)]
      exact min_le_left _ _
  have hstep : ∀ j, (tightProfile m σ S) (j + 1) ≤ (tightProfile m σ S) j + 1 := by
    intro j
    by_cases hj : j + 1 ≤ (policyMisses σ S σ.length)
    · obtain ⟨t', ht', hmiss', hpm', he'⟩ := hmid (j + 1) (by omega) hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have := card_le_pm σ S heager hR2 t' ht'.le
        rw [tp_zero]
        omega
      · obtain ⟨t, ht, hmiss, hpm, he⟩ := hmid j h0 (by omega)
        rw [he, he']
        have htt : t < t' := by
          by_contra hcon
          have := policyMisses_mono σ S (show t' ≤ t by omega)
          omega
        have hsub : S t' ⊆ insert σ[t] (S t) := by
          intro x hx
          rw [heager t' ht'.le, Finset.mem_inter, mem_loadedIn] at hx
          obtain ⟨⟨u, _, hu, humiss, hux⟩, hxd⟩ := hx
          have hut : u ≤ t := by
            by_contra hcon
            have h1 := policyMisses_mono σ S (show t + 1 ≤ u by omega)
            rw [policyMisses_succ, if_pos hmiss] at h1
            have h2 := policyMisses_mono σ S (show u + 1 ≤ t' by omega)
            rw [policyMisses_succ, if_pos humiss] at h2
            omega
          have hun : u < σ.length := by omega
          rw [List.getElem?_eq_getElem hun, Option.some.injEq] at hux
          rcases Nat.lt_or_ge u t with hlt | hge
          · rw [Finset.mem_insert]
            right
            rw [heager t ht.le, Finset.mem_inter, mem_loadedIn]
            refine ⟨⟨u, Nat.zero_le _, hlt, humiss, by rw [List.getElem?_eq_getElem hun, hux]⟩, ?_⟩
            rw [List.mem_toFinset] at hxd ⊢
            exact mem_drop_mono σ htt.le x hxd
          · have : u = t := by omega
            subst this
            rw [Finset.mem_insert]
            left
            exact hux.symm
        have := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le σ[t] (S t)
        omega
    · rw [tp_big m σ S (j + 1) (by omega)]
      by_cases hjF : j = (policyMisses σ S σ.length)
      · rw [hjF]; exact le_trans (min_le_right _ _) (by omega)
      · rw [tp_big m σ S j (by omega)]
        have := hm.2 j
        rcases le_total (m j) (tightProfile m σ S (policyMisses σ S σ.length)) with h | h
        · rw [min_eq_left h]
          exact le_trans (min_le_left _ _) this
        · rw [min_eq_right h]
          exact le_trans (min_le_right _ _) (by omega)
  have hmp : IsMemoryProfile (tightProfile m σ S) := ⟨hpos, hstep⟩
  have hlegal' : IsLegal (tightProfile m σ S) σ S :=
    ⟨hlegal.1, fun i hi => ⟨(hlegal.2 i hi).1, fun hni =>
      le_of_eq (hR3 i hi ((missB_iff σ S hi).mpr hni))⟩⟩
  have hopt' : IsOptimal (tightProfile m σ S) σ S := by
    refine ⟨hlegal', ?_⟩
    have := observation_3_1 (tightProfile m σ S) σ S hlegal' hR2 σ.length le_rfl
    rwa [List.take_length] at this
  have hR1' : LRUAlwaysMisses (augCap a s (tightProfile m σ S)) σ := by
    refine r1_mono (augCap a s m) (augCap a s (tightProfile m σ S)) ?_ σ hR1
    intro k
    unfold augCap
    exact Nat.mul_le_mul_left a (hle _)
  exact ⟨hmp, hle, hlegal', hmp, hopt', hR1', hR2, hR3⟩
