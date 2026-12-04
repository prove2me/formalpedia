-- Prove2me | solution 1 for MinModulusMission.binary_layer_residual_coin_collision_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-22T19:23:55.464994+00:00
-- url     : https://prove2.me/submissions/58c35df3-ce39-451e-9bef-6040ac5df0eb

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical Pointwise
namespace ResidualCoinLayerProof
open BinaryLayerExport
variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
theorem mem_cover (g : ι → G) (A : Finset ι) (d : ℕ) (x : G) :
    x ∈ cover g A d ↔ ∃ s : Multiset ι,
      s.card = d ∧ (∀ i ∈ s, i ∈ A) ∧ (s.map g).sum = x := by
  constructor
  · rintro hx
    obtain ⟨s, _, rfl⟩ := mem_image.mp hx
    refine ⟨s.val.map Subtype.val, ?_, ?_, ?_⟩
    · simpa using s.property
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
      exact j.property
    · simp [Multiset.map_map, Function.comp_def]
  · rintro ⟨s, hs, hA, rfl⟩
    let t : Multiset A := s.attach.map (fun i => ⟨i.val, hA i.val i.property⟩)
    have ht : t.card = d := by simpa [t] using hs
    apply mem_image.mpr
    refine ⟨⟨t, ht⟩, mem_univ _, ?_⟩
    simp [t, Multiset.map_map, Function.comp_def]

variable {n : ℕ}

theorem cover_eq_union (g : Fin n → G) (d : ℕ) :
    cover g univ (d+2) = squarefree g (d+2) ∪ repeated g univ d := by
  ext x
  rw [mem_union, mem_cover]
  constructor
  · rintro ⟨s, hs, _, rfl⟩
    by_cases hn : s.Nodup
    · left
      exact mem_image.mpr ⟨⟨s, hn⟩, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, rfl⟩
    · right
      rw [Multiset.nodup_iff_ne_cons_cons] at hn
      push Not at hn
      obtain ⟨i, t, rfl⟩ := hn
      apply mem_add.mpr
      refine ⟨(t.map g).sum, ?_, 2 • g i, mem_image.mpr ⟨i, mem_univ _, rfl⟩, ?_⟩
      · apply (mem_cover g univ d _).mpr
        refine ⟨t, ?_, fun _ _ => mem_univ _, rfl⟩
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs
      · simp only [Multiset.map_cons, Multiset.sum_cons, two_nsmul]
        abel
  · rintro (hx | hx)
    · obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      exact ⟨S.val, (mem_powersetCard.mp hS).2, fun _ _ => mem_univ _, rfl⟩
    · obtain ⟨u, hu, y, hy, rfl⟩ := mem_add.mp hx
      obtain ⟨t, ht, _, rfl⟩ := (mem_cover g univ d u).mp hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      refine ⟨i ::ₘ i ::ₘ t, by simp [ht], fun _ _ => mem_univ _, ?_⟩
      simp only [Multiset.map_cons, Multiset.sum_cons, two_nsmul]
      abel

theorem two_choose (n : ℕ) : 2*n.choose 2+n=n*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; nlinarith

theorem pointwise (r M : ℕ) : 2 * M * r ≤ M * (M + 1) + r * (r - 1) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rcases le_or_gt M k with hMk | hMk
    · obtain ⟨d, rfl⟩ : ∃ d, k = M + d := ⟨k - M, by omega⟩
      nlinarith
    · obtain ⟨d, rfl⟩ : ∃ d, M = k + 1 + d := ⟨M - (k + 1), by omega⟩
      nlinarith

theorem fiber_tangent (k t : ℕ) : t*k ≤ (t+1).choose 2+k.choose 2 := by
  have h := pointwise k t
  have hk := two_choose k
  have ht := two_choose (t+1)
  rw [Nat.mul_sub_one] at h
  rw [← hk, Nat.add_sub_cancel] at h
  nlinarith

theorem cover_succ (g : Fin n → G) (j : ℕ) :
    cover g univ (j+1) = cover g univ j + univ.image g := by
  ext x
  rw [mem_cover, mem_add]
  constructor
  · rintro ⟨s, hs, _, rfl⟩
    have hn : s ≠ 0 := by intro h; simp [h] at hs
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hn
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
    refine ⟨(t.map g).sum, (mem_cover g univ j _).mpr
      ⟨t, by simpa using hs, fun _ _ => mem_univ _, rfl⟩,
      g i, mem_image.mpr ⟨i, mem_univ _, rfl⟩, ?_⟩
    simp [add_comm]
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨t, ht, _, rfl⟩ := (mem_cover g univ j u).mp hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    refine ⟨i ::ₘ t, by simp [ht], fun _ _ => mem_univ _, ?_⟩
    simp [add_comm]

theorem twice_add (X Y : Finset G) : twice (X+Y) = twice X + twice Y := by
  ext x
  simp only [twice, mem_image, mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨2 • a, ⟨a, ha, rfl⟩, 2 • b, ⟨b, hb, rfl⟩, (nsmul_add ..).symm⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a+b, ⟨a, ha, b, hb, rfl⟩, nsmul_add ..⟩


theorem layer_decompose (g : Fin n → G) (m j : ℕ) :
    layer g (m+2) j =
      (squarefree g (m+2) + twice (cover g univ j)) ∪ layer g m (j+1) := by
  have hi : twice (univ.image g) = univ.image (fun i => 2 • g i) := by
    simp [twice, image_image, Function.comp_def]
  rw [layer, cover_eq_union, union_add]
  congr 1
  rw [layer, cover_succ, twice_add, hi, repeated]
  ac_rfl

theorem sources_image (g : Fin n → G) (m j : ℕ) :
    (sources g m j).image (value g) = squarefree g (m+2) + twice (cover g univ j) := by
  ext x
  simp only [sources, value, squarefree, twice, mem_image, mem_product, mem_add]
  constructor
  · rintro ⟨⟨y, S⟩, ⟨hy, hS⟩, rfl⟩
    exact ⟨∑ i ∈ S, g i, ⟨S, hS, rfl⟩, 2 • y, ⟨y, hy, rfl⟩, add_comm ..⟩
  · rintro ⟨u, ⟨S, hS, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(y, S), ⟨hy, hS⟩, add_comm ..⟩

theorem live_image (g : Fin n → G) (m j : ℕ) :
    (live g m j).image (value g) = top g m j := by
  ext x
  simp only [live, mem_image, mem_filter, top, mem_sdiff]
  constructor
  · rintro ⟨r, ⟨hr, hn⟩, rfl⟩
    refine ⟨?_, hn⟩
    rw [layer_decompose]
    exact mem_union_left _ (sources_image g m j ▸ mem_image.mpr ⟨r, hr, rfl⟩)
  · rintro ⟨hx, hn⟩
    rw [layer_decompose, mem_union] at hx
    have hx' := hx.resolve_right hn
    rw [← sources_image] at hx'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx'
    exact ⟨r, ⟨hr, hn⟩, rfl⟩

theorem second_moment (g : Fin n → G) (m j t : ℕ) :
    t * ((cover g univ j).card * n.choose (m+2)) ≤
      (t+1).choose 2 * (top g m j).card + collisions g m j +
        t * (landed g m j).card := by
  have hsrc : (sources g m j).card = (cover g univ j).card * n.choose (m+2) := by
    simp [sources]
  have hsplit : (landed g m j).card + (live g m j).card = (sources g m j).card :=
    card_filter_add_card_filter_not (s := sources g m j)
      (fun r => value g r ∈ layer g m (j+1))
  have hmap : ∀ r ∈ live g m j, value g r ∈ top g m j := by
    intro r hr
    rw [← live_image]
    exact mem_image.mpr ⟨r, hr, rfl⟩
  have hsum := card_eq_sum_card_fiberwise (f := value g)
    (s := live g m j) (t := top g m j) hmap
  change (live g m j).card = ∑ x ∈ top g m j, (fiber g m j x).card at hsum
  have hbound := sum_le_sum (s := top g m j)
    (fun x _ => fiber_tangent (fiber g m j x).card t)
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hbound
  rw [← hsum] at hbound
  change t * (live g m j).card ≤
    (top g m j).card * (t+1).choose 2 + collisions g m j at hbound
  rw [hsrc] at hsplit
  nlinarith only [hbound, hsplit]

end ResidualCoinLayerProof

namespace ResidualCoinCommonProof
open BinaryLayerExport ResidualCoinLayerProof
variable {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

def remove (g : Fin n → G) (i : Fin n) (r : G × Finset (Fin n)) :
    G × Finset (Fin n) := (r.1-g i,r.2)

theorem remove_injective (g : Fin n → G) (i : Fin n) :
    Function.Injective (remove g i) := by
  rintro ⟨y,S⟩ ⟨z,T⟩ h
  simp only [remove,Prod.mk.injEq] at h
  apply Prod.ext
  · simpa using congrArg (fun x : G => x+g i) h.1
  · exact h.2

theorem remove_value (g : Fin n → G) (i : Fin n) (r : G × Finset (Fin n)) :
    value g (remove g i r) = value g r - 2 • g i := by
  simp only [remove,value,nsmul_sub]
  abel

theorem cover_add_coin (g : Fin n → G) (i : Fin n) (j : ℕ) {y : G}
    (hy : y ∈ cover g univ j) : y+g i ∈ cover g univ (j+1) := by
  rw [cover_succ]
  exact mem_add.mpr ⟨y,hy,g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩

theorem landing_add_coin (g : Fin n → G) (i : Fin n) (m j : ℕ) {x : G}
    (hx : x ∈ layer g m (j+1)) : x+2 • g i ∈ layer g m (j+1+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply mem_add.mpr
  refine ⟨a,ha,2 • (y+g i),mem_image.mpr ⟨y+g i,cover_add_coin g i (j+1) hy,rfl⟩,?_⟩
  simp [nsmul_add,add_assoc]

theorem remove_live (g : Fin n → G) (i : Fin n) (m j : ℕ)
    (r : G × Finset (Fin n)) (hr : r ∈ live g m (j+1))
    (hi : r.1-g i ∈ cover g univ j) : remove g i r ∈ live g m j := by
  obtain ⟨hs,hn⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,(mem_product.mp hs).2⟩,?_⟩
  intro hland
  have h := landing_add_coin g i m j hland
  rw [remove_value,sub_add_cancel] at h
  exact hn h

noncomputable def anchoredFiber (g : Fin n → G) (i : Fin n) (m j : ℕ) (x : G) :
    Finset (G × Finset (Fin n)) :=
  (fiber g m (j+1) x).filter (fun r => r.1-g i ∈ cover g univ j)

theorem anchored_fiber_bound (g : Fin n → G) (i : Fin n) (m j : ℕ) (x : G) :
    (anchoredFiber g i m j x).card ≤ (fiber g m j (x-2 • g i)).card := by
  apply card_le_card_of_injOn (remove g i)
  · intro r hr
    obtain ⟨hf,hi⟩ := mem_filter.mp hr
    obtain ⟨hl,he⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    exact ⟨remove_live g i m j r hl hi,by rw [remove_value,he]⟩
  · exact (remove_injective g i).injOn

theorem fiber_empty_off_top (g : Fin n → G) (m j : ℕ) (x : G)
    (hx : x ∉ top g m j) : fiber g m j x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hl,he⟩ := mem_filter.mp hr
  apply hx
  rw [← live_image]
  exact mem_image.mpr ⟨r,hl,he⟩

variable [Fintype G]

theorem collisions_eq_sum (g : Fin n → G) (m j : ℕ) :
    collisions g m j = ∑ x : G, (fiber g m j x).card.choose 2 := by
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [fiber_empty_off_top g m j x hx]
  simp

theorem translated_collision_sum (g : Fin n → G) (m j : ℕ) (a : G) :
    (∑ x : G, (fiber g m j (x-a)).card.choose 2) = collisions g m j := by
  rw [collisions_eq_sum]
  refine sum_bij (fun x _ => x-a) ?_ ?_ ?_ ?_
  · intro x _; exact mem_univ _
  · intro x _ y _ h
    simpa using congrArg (fun z : G => z+a) h
  · intro y _; exact ⟨y+a,mem_univ _,add_sub_cancel_right y a⟩
  · intro x _; rfl

/-- For one fixed removable original coin, every collision is charged at most
once to a collision in the preceding halved layer. -/
theorem anchored_collision_bound (g : Fin n → G) (i : Fin n) (m j : ℕ) :
    (∑ x : G, (anchoredFiber g i m j x).card.choose 2) ≤ collisions g m j := by
  calc
    _ ≤ ∑ x : G, (fiber g m j (x-2 • g i)).card.choose 2 :=
      sum_le_sum (fun x _ => Nat.choose_le_choose 2 (anchored_fiber_bound g i m j x))
    _ = _ := translated_collision_sum g m j (2 • g i)

/-- Summing over anchors counts a collision once for each common removable
coin. In particular it bounds the number having at least one such coin. -/
theorem all_anchors_collision_bound (g : Fin n → G) (m j : ℕ) :
    (∑ i : Fin n, ∑ x : G, (anchoredFiber g i m j x).card.choose 2) ≤
      n * collisions g m j := by
  have h := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => anchored_collision_bound g i m j)
  simpa using h

/-- The C2 layer reduces to C1 at the same squarefree residual degree. -/
theorem c2_shared_coin_bound (g : Fin n → G) (m : ℕ) :
    (∑ i : Fin n, ∑ x : G, (anchoredFiber g i m 1 x).card.choose 2) ≤
      n * collisions g m 1 := all_anchors_collision_bound g m 1

end ResidualCoinCommonProof

namespace BinaryLayerResidualCoinProof
open BinaryLayerExport ResidualCoinLayerProof
variable {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

def erase (i : Fin n) (r : G × Finset (Fin n)) : G × Finset (Fin n) :=
  (r.1,r.2.erase i)

theorem erase_injective (i : Fin n) (r s : G × Finset (Fin n))
    (hr : i ∈ r.2) (hs : i ∈ s.2) (he : erase i r = erase i s) : r=s := by
  have hh := congrArg (fun p : G × Finset (Fin n) => p.1) he
  change r.1=s.1 at hh
  have ht := congrArg (fun p : G × Finset (Fin n) => p.2) he
  change r.2.erase i=s.2.erase i at ht
  apply Prod.ext hh
  rw [← insert_erase hr,← insert_erase hs,ht]

theorem erase_value (g : Fin n → G) (i : Fin n) (r : G × Finset (Fin n))
    (hi : i ∈ r.2) : value g (erase i r)=value g r-g i := by
  have h := sum_erase_add r.2 g hi
  simp only [value,erase]
  rw [← h]
  abel

theorem residual_landing_add (g : Fin n → G) (i : Fin n) (m j : ℕ) {x : G}
    (hx : x ∈ layer g m (j+1)) : x+g i ∈ layer g (m+1) (j+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨a+g i,ResidualCoinCommonProof.cover_add_coin g i m ha,b,hb,by abel⟩

theorem erase_live (g : Fin n → G) (i : Fin n) (m j : ℕ)
    (r : G × Finset (Fin n)) (hr : r ∈ live g (m+1) j)
    (hi : i ∈ r.2) : erase i r ∈ live g m j := by
  obtain ⟨hs,hn⟩ := mem_filter.mp hr
  obtain ⟨hy,hS⟩ := mem_product.mp hs
  have hc := (mem_powersetCard.mp hS).2
  have he := card_erase_add_one hi
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_powersetCard.mpr ⟨subset_univ _,by
    change (r.2.erase i).card=m+2
    omega⟩⟩,?_⟩
  intro hland
  have h := residual_landing_add g i m j hland
  rw [erase_value g i r hi,sub_add_cancel] at h
  exact hn h

noncomputable def anchoredFiber (g : Fin n → G) (i : Fin n) (m j : ℕ) (x : G) :
    Finset (G × Finset (Fin n)) := (fiber g (m+1) j x).filter (fun r => i ∈ r.2)

theorem anchored_fiber_bound (g : Fin n → G) (i : Fin n) (m j : ℕ) (x : G) :
    (anchoredFiber g i m j x).card ≤ (fiber g m j (x-g i)).card := by
  apply card_le_card_of_injOn (erase i)
  · intro r hr
    obtain ⟨hf,hi⟩ := mem_filter.mp hr
    obtain ⟨hl,he⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    exact ⟨erase_live g i m j r hl hi,by rw [erase_value g i r hi,he]⟩
  · intro r hr s hs he
    exact erase_injective i r s (mem_filter.mp hr).2 (mem_filter.mp hs).2 he

/-- At two residual coordinates, deletion reaches one coordinate. There is
no next binary layer to exclude, so this fiber is intentionally unrestricted. -/
noncomputable def singletonFiber (g : Fin n → G) (j : ℕ) (x : G) :
    Finset (G × Finset (Fin n)) :=
  ((cover g univ j) ×ˢ univ.powersetCard 1).filter (fun r => value g r=x)

theorem boundary_fiber_bound (g : Fin n → G) (i : Fin n) (j : ℕ) (x : G) :
    ((fiber g 0 j x).filter (fun r => i ∈ r.2)).card ≤
      (singletonFiber g j (x-g i)).card := by
  apply card_le_card_of_injOn (erase i)
  · intro r hr
    obtain ⟨hf,hi⟩ := mem_filter.mp hr
    obtain ⟨hl,hval⟩ := mem_filter.mp hf
    have hs := (mem_filter.mp hl).1
    obtain ⟨hy,hS⟩ := mem_product.mp hs
    have hc := (mem_powersetCard.mp hS).2
    have he := card_erase_add_one hi
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩,?_⟩
    · change (r.2.erase i).card=1
      omega
    · rw [erase_value g i r hi,hval]
  · intro r hr s hs he
    exact erase_injective i r s (mem_filter.mp hr).2 (mem_filter.mp hs).2 he

variable [Fintype G]

theorem all_anchors_collision_bound (g : Fin n → G) (m j : ℕ) :
    (∑ i : Fin n, ∑ x : G, (anchoredFiber g i m j x).card.choose 2) ≤
      n * collisions g m j := by
  have hp (i : Fin n) :
      (∑ x : G, (anchoredFiber g i m j x).card.choose 2) ≤ collisions g m j := by
    calc
      _ ≤ ∑ x : G, (fiber g m j (x-g i)).card.choose 2 :=
        sum_le_sum (fun x _ => Nat.choose_le_choose 2 (anchored_fiber_bound g i m j x))
      _ = _ := ResidualCoinCommonProof.translated_collision_sum g m j (g i)
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hp i)
  simpa using h

theorem boundary_collision_bound (g : Fin n → G) (j : ℕ) :
    (∑ i : Fin n, ∑ x : G, ((fiber g 0 j x).filter (fun r => i ∈ r.2)).card.choose 2) ≤
      n * ∑ x : G, (singletonFiber g j x).card.choose 2 := by
  have hp (i : Fin n) :
      (∑ x : G, ((fiber g 0 j x).filter (fun r => i ∈ r.2)).card.choose 2) ≤
      ∑ x : G, (singletonFiber g j x).card.choose 2 := by
    calc
      _ ≤ ∑ x : G, (singletonFiber g j (x-g i)).card.choose 2 :=
        sum_le_sum (fun x _ => Nat.choose_le_choose 2 (boundary_fiber_bound g i j x))
      _ = _ := by
        refine sum_bij (fun x _ => x-g i) ?_ ?_ ?_ ?_
        · intro x _; exact mem_univ _
        · intro x _ y _ h
          simpa using congrArg (fun z : G => z+g i) h
        · intro y _; exact ⟨y+g i,mem_univ _,add_sub_cancel_right y (g i)⟩
        · intro x _; rfl
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hp i)
  simpa using h

end BinaryLayerResidualCoinProof

theorem solution
    {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (g : Fin n → G) (m j : ℕ) :
    ((∑ i : Fin n, ∑ x : G,
      ((BinaryLayerExport.fiber g (m+1) j x).filter
        (fun r => i ∈ r.2)).card.choose 2) ≤ n * BinaryLayerExport.collisions g m j) ∧
    ((∑ i : Fin n, ∑ x : G,
      ((BinaryLayerExport.fiber g 0 j x).filter
        (fun r => i ∈ r.2)).card.choose 2) ≤
      n * ∑ x : G,
        (((BinaryLayerExport.cover g univ j) ×ˢ univ.powersetCard 1).filter
          (fun r => BinaryLayerExport.value g r=x)).card.choose 2) := by
  exact ⟨BinaryLayerResidualCoinProof.all_anchors_collision_bound g m j,
    BinaryLayerResidualCoinProof.boundary_collision_bound g j⟩

#print axioms solution
