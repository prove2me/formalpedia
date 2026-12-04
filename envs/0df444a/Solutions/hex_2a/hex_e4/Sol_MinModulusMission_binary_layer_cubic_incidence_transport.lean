-- Prove2me | solution 1 for MinModulusMission.binary_layer_cubic_incidence_transport
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-22T19:44:35.335774+00:00
-- url     : https://prove2.me/submissions/25445dfd-8f3a-4d0f-a074-d9154c343b2c

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
open scoped Classical Pointwise
namespace CubicSwitchLayerProof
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

theorem cover_add_coin (g : Fin n → G) (i : Fin n) (j : ℕ) {y : G}
    (hy : y ∈ cover g univ j) : y+g i ∈ cover g univ (j+1) := by
  rw [cover_succ]
  exact mem_add.mpr ⟨y,hy,g i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩
end CubicSwitchLayerProof

namespace BinaryLayerCubicSwitchProof
open BinaryLayerExport CubicSwitchLayerProof
variable {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

def changeSource (g : Fin n → G) (a b u v : Fin n)
    (r : G × Finset (Fin n)) : G × Finset (Fin n) :=
  (r.1-g a+g b, insert v (r.2.erase u))

theorem sum_mem_cover (g : Fin n → G) (S : Finset (Fin n)) :
    (∑ i ∈ S, g i) ∈ cover g univ S.card := by
  exact (mem_cover g univ S.card _).mpr
    ⟨S.val,rfl,fun _ _ => mem_univ _,rfl⟩

theorem no_repeated_residual (g : Fin n → G) (a b u v : Fin n) (m j : ℕ)
    (r : G × Finset (Fin n)) (hr : r ∈ live g m (j+1))
    (ha : r.1-g a ∈ cover g univ j) (hu : u ∈ r.2)
    (he : 2 • g a+g u=2 • g b+g v) : v ∉ r.2.erase u := by
  intro hv
  obtain ⟨hs,hn⟩ := mem_filter.mp hr
  have hc := (mem_powersetCard.mp (mem_product.mp hs).2).2
  have hcu := card_erase_add_one hu
  have hcv := card_erase_add_one hv
  have hsize : ((r.2.erase u).erase v).card=m := by omega
  have hsum := sum_mem_cover g ((r.2.erase u).erase v)
  rw [hsize] at hsum
  have hhalf := CubicSwitchLayerProof.cover_add_coin g v (j+1)
    (CubicSwitchLayerProof.cover_add_coin g b j ha)
  have hval : value g r =
      (∑ i ∈ (r.2.erase u).erase v, g i)+2 • (r.1-g a+g b+g v) := by
    have h1 := sum_erase_add r.2 g hu
    have h2 := sum_erase_add (r.2.erase u) g hv
    simp only [value]
    rw [← h1,← h2]
    simp only [nsmul_add,nsmul_sub]
    have he' : g u=2 • g b+g v-2 • g a := by rw [← he]; abel
    rw [he']
    simp only [two_nsmul]
    abel
  apply hn
  rw [hval]
  exact mem_add.mpr ⟨_,hsum,_,mem_image.mpr ⟨_,hhalf,rfl⟩,rfl⟩

theorem change_value (g : Fin n → G) (a b u v : Fin n)
    (r : G × Finset (Fin n)) (hu : u ∈ r.2) (hv : v ∉ r.2.erase u)
    (he : 2 • g a+g u=2 • g b+g v) :
    value g (changeSource g a b u v r)=value g r := by
  have hsum := sum_erase_add r.2 g hu
  simp only [changeSource,value,sum_insert hv,nsmul_add,nsmul_sub]
  have he' : g u=2 • g b+g v-2 • g a := by rw [← he]; abel
  rw [← hsum,he']
  abel

theorem change_live (g : Fin n → G) (a b u v : Fin n) (m j : ℕ)
    (r : G × Finset (Fin n)) (hr : r ∈ live g m (j+1))
    (ha : r.1-g a ∈ cover g univ j) (hu : u ∈ r.2)
    (he : 2 • g a+g u=2 • g b+g v) :
    changeSource g a b u v r ∈ live g m (j+1) := by
  have hv := no_repeated_residual g a b u v m j r hr ha hu he
  obtain ⟨hs,hn⟩ := mem_filter.mp hr
  have hc := (mem_powersetCard.mp (mem_product.mp hs).2).2
  have hcu := card_erase_add_one hu
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact CubicSwitchLayerProof.cover_add_coin g b j ha
  · apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    change (insert v (r.2.erase u)).card=m+2
    rw [card_insert_of_notMem hv]
    omega
  · rw [change_value g a b u v r hu hv he]
    exact hn

theorem change_inverse (g : Fin n → G) (a b u v : Fin n)
    (r : G × Finset (Fin n)) (hu : u ∈ r.2) (hv : v ∉ r.2.erase u) :
    changeSource g b a v u (changeSource g a b u v r)=r := by
  apply Prod.ext
  · simp only [changeSource]
    abel
  · change insert u ((insert v (r.2.erase u)).erase v)=r.2
    rw [erase_insert hv,insert_erase hu]

noncomputable def anchoredFiber (g : Fin n → G) (a u : Fin n)
    (m j : ℕ) (x : G) : Finset (G × Finset (Fin n)) :=
  (fiber g m (j+1) x).filter (fun r => r.1-g a ∈ cover g univ j ∧ u ∈ r.2)

theorem change_mem (g : Fin n → G) (a b u v : Fin n) (m j : ℕ) (x : G)
    (he : 2 • g a+g u=2 • g b+g v)
    (r : G × Finset (Fin n)) (hr : r ∈ anchoredFiber g a u m j x) :
    changeSource g a b u v r ∈ anchoredFiber g b v m j x := by
  obtain ⟨hf,ha,hu⟩ := mem_filter.mp hr
  obtain ⟨hl,hx⟩ := mem_filter.mp hf
  have hv := no_repeated_residual g a b u v m j r hl ha hu he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨change_live g a b u v m j r hl ha hu he,?_⟩,?_,?_⟩
  · rw [change_value g a b u v r hu hv he,hx]
  · simpa only [changeSource,add_sub_cancel_right] using ha
  · exact mem_insert_self _ _

theorem anchored_card_le (g : Fin n → G) (a b u v : Fin n) (m j : ℕ) (x : G)
    (he : 2 • g a+g u=2 • g b+g v) :
    (anchoredFiber g a u m j x).card ≤ (anchoredFiber g b v m j x).card := by
  apply card_le_card_of_injOn (changeSource g a b u v)
  · exact fun r hr => change_mem g a b u v m j x he r hr
  · intro r hr s hs heq
    have hr' := mem_filter.mp hr
    have hs' := mem_filter.mp hs
    have hvr := no_repeated_residual g a b u v m j r
      (mem_filter.mp hr'.1).1 hr'.2.1 hr'.2.2 he
    have hvs := no_repeated_residual g a b u v m j s
      (mem_filter.mp hs'.1).1 hs'.2.1 hs'.2.2 he
    have h := congrArg (changeSource g b a v u) heq
    rw [change_inverse g a b u v r hr'.2.2 hvr,
      change_inverse g a b u v s hs'.2.2 hvs] at h
    exact h

/-- A cubic relation gives an exact incidence count inside each live fiber. -/
theorem anchored_card_eq (g : Fin n → G) (a b u v : Fin n) (m j : ℕ) (x : G)
    (he : 2 • g a+g u=2 • g b+g v) :
    (anchoredFiber g a u m j x).card = (anchoredFiber g b v m j x).card := by
  exact Nat.le_antisymm (anchored_card_le g a b u v m j x he)
    (anchored_card_le g b a v u m j x he.symm)

/-- A cubic exchange also gives an explicit path of length at most two
using shared residual coordinates. Thus distinct inherited components
cannot have intersecting sets of cubic anchor values. -/
theorem residual_bridge (g : Fin n → G) (a b u v : Fin n) (m j : ℕ) (x : G)
    (r s : G × Finset (Fin n)) (hr : r ∈ anchoredFiber g a u m j x)
    (hs : s ∈ fiber g m (j+1) x) (hv : v ∈ s.2)
    (he : 2 • g a+g u=2 • g b+g v) :
    ∃ q ∈ fiber g m (j+1) x, (r.2 ∩ q.2).Nonempty ∧ (q.2 ∩ s.2).Nonempty := by
  have hq := change_mem g a b u v m j x he r hr
  refine ⟨changeSource g a b u v r,(mem_filter.mp hq).1,?_,?_⟩
  · have hr' := mem_filter.mp hr
    have hsrc := (mem_filter.mp (mem_filter.mp hr'.1).1).1
    have hc := (mem_powersetCard.mp (mem_product.mp hsrc).2).2
    have herase := card_erase_add_one hr'.2.2
    have hn : (r.2.erase u).Nonempty := card_pos.mp (by omega)
    obtain ⟨w,hw⟩ := hn
    exact ⟨w,mem_inter.mpr ⟨(mem_erase.mp hw).2,mem_insert_of_mem hw⟩⟩
  · exact ⟨v,mem_inter.mpr ⟨mem_insert_self _ _,hv⟩⟩

end BinaryLayerCubicSwitchProof

theorem solution
    {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : Fin n → G) (a b u v : Fin n) (m j : ℕ) (x : G)
    (he : 2 • g a+g u=2 • g b+g v) :
    (((BinaryLayerExport.fiber g m (j+1) x).filter
        (fun r => r.1-g a ∈ BinaryLayerExport.cover g univ j ∧ u ∈ r.2)).card =
      ((BinaryLayerExport.fiber g m (j+1) x).filter
        (fun r => r.1-g b ∈ BinaryLayerExport.cover g univ j ∧ v ∈ r.2)).card) ∧
    (∀ r s : G × Finset (Fin n),
      r ∈ BinaryLayerExport.fiber g m (j+1) x →
      s ∈ BinaryLayerExport.fiber g m (j+1) x →
      r.1-g a ∈ BinaryLayerExport.cover g univ j → u ∈ r.2 → v ∈ s.2 →
      ∃ q ∈ BinaryLayerExport.fiber g m (j+1) x,
        (r.2 ∩ q.2).Nonempty ∧ (q.2 ∩ s.2).Nonempty) := by
  refine ⟨BinaryLayerCubicSwitchProof.anchored_card_eq g a b u v m j x he,?_⟩
  intro r s hr hs ha hu hv
  exact BinaryLayerCubicSwitchProof.residual_bridge g a b u v m j x r s
    (mem_filter.mpr ⟨hr,ha,hu⟩) hs hv he

#print axioms solution
