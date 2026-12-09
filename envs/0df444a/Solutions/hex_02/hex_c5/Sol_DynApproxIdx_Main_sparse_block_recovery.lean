-- Prove2me | solution 1 for DynApproxIdx.Main.sparse_block_recovery
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:44:04.734957+00:00
-- url     : https://prove2.me/submissions/1e5ecec8-d1db-4bc7-b7d5-72b8c621f624

import Definitions.hex_17.hex_58.Def_DynApproxIdx_Main_AnchorRecovery

open DynApproxIdx.Main

private theorem next_spec (i : ℕ) (center : ℕ → Finset ℕ) (p : Finset ℕ) (j : ℕ) :
    j ∈ nextMarked i center p ↔
      (j ≠ i ∧ j ∈ p) ∨ (0 < i ∧ (center i).Nonempty ∧ j = i - 1) := by
  by_cases h : 0 < i ∧ (center i).Nonempty
  · simp [nextMarked, h, or_comm]
  · simp [nextMarked, h, ← and_assoc]

private theorem walk_spec (center : ℕ → Finset ℕ) (f : ℕ) (p : Finset ℕ)
    (bound : ∀ i ∈ p, i < f) :
    let l := markedWalk center f p
    l.Nodup ∧ (∀ i ∈ p, i ∈ l) ∧ (∀ i ∈ l, ∃ j ∈ p, i ≤ j) ∧
      (∀ i ∈ l, 0 < i → (center i).Nonempty → i - 1 ∈ l) ∧
      (∀ i ∈ l, i ∈ p ∨ ∃ j ∈ l, 0 < j ∧ (center j).Nonempty ∧ i = j - 1) := by
  induction f generalizing p with
  | zero =>
    have : p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := bound i hi; omega)
    simp [markedWalk, this]
  | succ f ih =>
    by_cases hp : p.Nonempty
    · let i := p.max' hp
      have hi : i ∈ p := p.max'_mem hp
      have top (j) (hj : j ∈ p) : j ≤ i := p.le_max' j hj
      have small (j) (hj : j ∈ nextMarked i center p) : j < i := by
        rcases (next_spec ..).mp hj with ⟨hne, hjp⟩ | ⟨hpos, _, rfl⟩
        · exact lt_of_le_of_ne (top j hjp) hne
        · omega
      have lim (j) (hj : j ∈ nextMarked i center p) : j < f := by
        have := small j hj
        have := bound i hi
        omega
      obtain ⟨hnd, hinit, hup, hclose, hfrom⟩ := ih (nextMarked i center p) lim
      let tail := markedWalk center f (nextMarked i center p)
      have beneath (j) (hj : j ∈ tail) : j < i := by
        obtain ⟨z, hz, hzj⟩ := hup j hj
        exact lt_of_le_of_lt hzj (small z hz)
      change (markedWalk center (f + 1) p).Nodup ∧ _
      rw [markedWalk, dif_pos hp]
      change (i :: tail).Nodup ∧ (∀ j ∈ p, j ∈ i :: tail) ∧
        (∀ j ∈ i :: tail, ∃ z ∈ p, j ≤ z) ∧
        (∀ j ∈ i :: tail, 0 < j → (center j).Nonempty → j - 1 ∈ i :: tail) ∧
        (∀ j ∈ i :: tail, j ∈ p ∨ ∃ z ∈ i :: tail, 0 < z ∧ (center z).Nonempty ∧ j = z - 1)
      refine ⟨List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl i) (beneath i hm), hnd⟩, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · simp [he]
        · exact List.mem_cons_of_mem _ (hinit j ((next_spec ..).mpr (Or.inl ⟨he,hj⟩)))
      · intro j hj
        refine ⟨i, hi, ?_⟩
        rcases List.mem_cons.mp hj with rfl | hm
        · rfl
        · exact (beneath j hm).le
      · intro j hj hpos hc
        rcases List.mem_cons.mp hj with rfl | hm
        · exact List.mem_cons_of_mem _ (hinit _ ((next_spec ..).mpr (Or.inr ⟨hpos,hc,rfl⟩)))
        · exact List.mem_cons_of_mem _ (hclose j hm hpos hc)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hm
        · exact Or.inl hi
        rcases hfrom j hm with hnext | ⟨z,hz,hpos,hc,he⟩
        · rcases (next_spec ..).mp hnext with ⟨_, hjp⟩ | ⟨hpos,hc,he⟩
          · exact Or.inl hjp
          · exact Or.inr ⟨i, List.mem_cons_self, hpos,hc,he⟩
        · exact Or.inr ⟨z,List.mem_cons_of_mem _ hz,hpos,hc,he⟩
    · have he : p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      simp [markedWalk, he]

theorem solution (t m : ℕ) (A seeds : Finset ℕ) (raw : ℕ → Finset ℕ)
    (h : RecoveryGeometry t m A seeds raw) :
    let order := recoveryOrder t m seeds raw
    let out := recoveryOutput t m seeds raw
    out.Nodup ∧ (∀ a, a ∈ out ↔ a ∈ A) ∧ order.length ≤ 2 * A.card ∧
      (∑ i ∈ order.toFinset, (raw i).card) ≤ 3 * A.card := by
  classical
  let center := centralStarts m raw
  let p := seeds.image (· / m)
  let l := recoveryOrder t m seeds raw
  have bound (i) (hi : i ∈ p) : i < t + 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    have := h.bounded a (h.seeds_sound ha)
    have := Nat.div_le_self a m
    omega
  obtain ⟨hnd,hseed,_,hclose,hfrom⟩ := walk_spec center (t+1) p bound
  have inCenter {i a} : a ∈ center i ↔ a ∈ raw i ∧ a / m = i := Finset.mem_filter
  have allVisited (a) (ha : a ∈ A) : a / m ∈ l := by
    by_contra hm
    let miss := A.filter (fun x => x/m ∉ l)
    have haMiss : a ∈ miss := Finset.mem_filter.mpr ⟨ha, hm⟩
    have hn : miss.Nonempty := ⟨a,haMiss⟩
    let x := miss.max' hn
    obtain ⟨hx, hxMiss⟩ := Finset.mem_filter.mp (miss.max'_mem hn)
    change x / m ∉ l at hxMiss
    change x ∈ A at hx
    rcases h.covers x hx with hs | ⟨y,hy,hxy,hyx⟩
    · exact hxMiss (hseed _ (Finset.mem_image.mpr ⟨x,hs,rfl⟩))
    · have hvis : y / m ∈ l := by
        by_contra hn
        have yMiss : y ∈ miss := Finset.mem_filter.mpr ⟨hy,hn⟩
        have hle : y ≤ x := miss.le_max' y yMiss
        omega
      have hlo : x/m ≤ y/m := Nat.div_le_div_right hxy.le
      have hhi : y/m ≤ x/m+1 := by
        simpa [Nat.add_div_right x h.positive] using (Nat.div_le_div_right (c := m) hyx.le)
      by_cases he : x/m = y/m
      · exact hxMiss (he ▸ hvis)
      · have cp : (center (y/m)).Nonempty := ⟨y, inCenter.mpr ⟨h.center_complete y hy, rfl⟩⟩
        have eq : y/m = x/m+1 := le_antisymm hhi (Nat.succ_le_of_lt (lt_of_le_of_ne hlo he))
        have prev := hclose _ hvis (eq.symm ▸ Nat.zero_lt_succ _) cp
        have prev' : y/m-1 ∈ l := prev
        have back : y/m-1 = x/m := by rw [eq, Nat.add_sub_cancel]
        exact hxMiss (back ▸ prev')
  have visitedCard : l.length ≤ 2*A.card := by
    let occupied := A.image (· / m)
    have hop : ∀ i, (center i).Nonempty → i ∈ occupied := by
      intro i ⟨a, ha⟩
      obtain ⟨hr, hd⟩ := inCenter.mp ha
      exact Finset.mem_image.mpr ⟨a,h.raw_sound i hr,hd⟩
    have inc : l.toFinset ⊆ occupied ∪ occupied.image (· - 1) := by
      intro i hi
      rcases hfrom i (List.mem_toFinset.mp hi) with hip | ⟨j,_,_,hc,he⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hip
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨a,h.seeds_sound ha,rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j,hop j hc,he.symm⟩))
    have noDup : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
    have c0 := Finset.card_le_card inc
    have c1 := Finset.card_union_le occupied (occupied.image (· - 1))
    have c2 : occupied.card ≤ A.card := Finset.card_image_le
    have c3 : (occupied.image (·-1)).card ≤ occupied.card := Finset.card_image_le
    omega
  have overlaps : (∑ i ∈ l.toFinset, (raw i).card) ≤ 3*A.card := by
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.2 / m - x.1)
    have into : Set.MapsTo f (↑(l.toFinset.sigma raw)) (↑(A ×ˢ Finset.range 3)) := by
      rintro ⟨i,a⟩ hi
      obtain ⟨_,hr⟩ := Finset.mem_sigma.mp hi
      obtain ⟨_,hu⟩ := h.raw_near i a hr
      exact Finset.mem_product.mpr ⟨h.raw_sound i hr, Finset.mem_range.mpr (by dsimp [f]; omega)⟩
    have inj : Set.InjOn f (↑(l.toFinset.sigma raw)) := by
      rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
      obtain ⟨h1,h2⟩ := Prod.ext_iff.mp eq
      change a = b at h1
      subst b
      change a/m-i=a/m-j at h2
      have il := (h.raw_near i a (Finset.mem_sigma.mp hi).2).1
      have jl := (h.raw_near j a (Finset.mem_sigma.mp hj).2).1
      have : i = j := by omega
      subst j
      rfl
    simpa [Finset.card_sigma, Nat.mul_comm] using Finset.card_le_card_of_injOn f into inj
  refine ⟨List.nodup_flatMap.mpr ⟨fun i _ => (center i).nodup_toList, ?_⟩, ?_, visitedCard, overlaps⟩
  · apply hnd.pairwise_of_forall_ne
    intro i _ j _ hij a ha hb
    have ea := (inCenter.mp (Finset.mem_toList.mp ha)).2
    have eb := (inCenter.mp (Finset.mem_toList.mp hb)).2
    exact hij (ea.symm.trans eb)
  · intro a
    change a ∈ l.flatMap (fun i => (center i).toList) ↔ _
    simp only [List.mem_flatMap, Finset.mem_toList]
    exact ⟨fun ⟨i,_,hc⟩ => h.raw_sound i (inCenter.mp hc).1,
      fun ha => ⟨_, allVisited a ha, inCenter.mpr ⟨h.center_complete a ha, rfl⟩⟩⟩
