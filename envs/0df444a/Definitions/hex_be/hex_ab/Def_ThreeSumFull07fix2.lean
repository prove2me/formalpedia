-- Prove2me | Definitions.hex_be.hex_ab.Def_ThreeSumFull07fix2
-- name    : ThreeSumFull07fix2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:55:34.540515+00:00
-- url     : https://prove2.me/theorems/beab5c95-7e14-5a5c-aa1d-a098353428c3
-- title:
--   ThreeSumFull07fix2
-- statement:
--   ThreeSumFull07fix2 following staged handoff wave6/threesum/handoffs/threesum/07fix2/chunk_07fix2.lean. Three-sum full-closure chunk 07fix2 continuing the ThreeSumFull sequence; predecessor ThreeSumFull06fix2 is now published (job 3b3f55ee PUBLISHED tid 85ad6804-db2d-59a4-9760-c667e3a34283, run151 GET-once). Prelude-free (count 0 recomputed run151); imports Def_ThreeSumFull06fix2. Sandbox-validated under Lean v4.33.1 (build_07fix2_cont6.log RESULT exit=0).
-- source:
--   Local v4.33.1 port; see wave6/threesum/handoffs/threesum/07fix2/chunk_07fix2.lean (gate run151).

import Definitions.hex_85.hex_ad.Def_ThreeSumFull06fix2
import Mathlib
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.BandRawAIndex (from Submission/Submission/ThreeSum/BandRawAIndex.lean) -/

/-!
# Physical incidence indices and their exact owner coordinates

An incidence at position `count owner + localA` retains that physical
owner and its sorted A coordinate. Every emitted index has exactly this
form, including equal values emitted by different owners.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows

set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

def labelAt (n g : ℕ) (rs : List Record) (i : ℕ) : Label :=
  (items n g rs).getD i default

def ownerRecord (n g : ℕ) (rs : List Record) (i : ℕ) : Record :=
  rs.getD (labelAt n g rs i).owner default

def localA (n g : ℕ) (rs : List Record) (i : ℕ) : ℕ :=
  (labelAt n g rs i).position-BandPartition.start g (ownerRecord n g rs i).a

theorem index_lt_firstRows {n g s i j : ℕ} {rs : List Record}
    (hs : s < i) (hj : j < (row n g s (rs.getD s default)).length) :
    count n g rs s+j < (firstRows n g rs i).length := by
  have hm := count_mono n g rs (show s+1 ≤ i by omega)
  rw [count_succ] at hm
  change count n g rs s+j < count n g rs i
  omega

theorem index_lt_items {n g s j : ℕ} {rs : List Record}
    (hs : s < rs.length) (hj : j < (row n g s (rs.getD s default)).length) :
    count n g rs s+j < (items n g rs).length := index_lt_firstRows hs hj

theorem firstRows_getD {n g s i j : ℕ} {rs : List Record}
    (hs : s < i) (hj : j < (row n g s (rs.getD s default)).length) :
    (firstRows n g rs i).getD (count n g rs s+j) default=
      ⟨s,BandPartition.start g (rs.getD s default).a+j⟩ := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [firstRows_succ]
    by_cases hsi : s < i
    · rw [List.getD_append _ _ _ _ (index_lt_firstRows hsi hj)]
      exact ih hsi
    · have he : s=i := by omega
      subst s
      rw [List.getD_append_right _ _ _ _ (by change count n g rs i ≤ count n g rs i+j; omega)]
      change (row n g i (rs.getD i default)).getD (count n g rs i+j-count n g rs i) default=_
      rw [Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ hj,row_getElem hj]

theorem items_getD {n g s j : ℕ} {rs : List Record}
    (hs : s < rs.length) (hj : j < (row n g s (rs.getD s default)).length) :
    labelAt n g rs (count n g rs s+j)=
      ⟨s,BandPartition.start g (rs.getD s default).a+j⟩ := firstRows_getD hs hj

theorem firstRows_index {n g i k : ℕ} {rs : List Record}
    (hk : k < (firstRows n g rs i).length) :
    ∃ s < i, ∃ j < (row n g s (rs.getD s default)).length,
      k=count n g rs s+j := by
  induction i with
  | zero => simp at hk
  | succ i ih =>
    by_cases hki : k < (firstRows n g rs i).length
    · obtain ⟨s,hs,j,hj,he⟩ := ih hki
      exact ⟨s,by omega,j,hj,he⟩
    · have hlen : (firstRows n g rs (i+1)).length=
          count n g rs i+(row n g i (rs.getD i default)).length := by
        rw [firstRows_succ,List.length_append]
        rfl
      rw [hlen] at hk
      change ¬ k < count n g rs i at hki
      exact ⟨i,by omega,k-count n g rs i,by omega,by omega⟩

theorem items_index {n g k : ℕ} {rs : List Record}
    (hk : k < (items n g rs).length) :
    ∃ s < rs.length, ∃ j < (row n g s (rs.getD s default)).length,
      k=count n g rs s+j := firstRows_index hk

theorem at_mem {n g k : ℕ} {rs : List Record}
    (hk : k < (items n g rs).length) : labelAt n g rs k ∈ items n g rs := by
  rw [labelAt,List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem at_bounds {n g k : ℕ} {rs : List Record}
    (hk : k < (items n g rs).length) :
    (labelAt n g rs k).owner < rs.length ∧
      (ownerRecord n g rs k).flag=1 ∧
      BandPartition.start g (ownerRecord n g rs k).a ≤ (labelAt n g rs k).position ∧
      (labelAt n g rs k).position < BandPartition.stop n g (ownerRecord n g rs k).a := by
  have hh := mem_firstRows.mp (at_mem hk)
  have hr := mem_row.mp hh.2
  exact ⟨hh.1,hr.1,hr.2.2.1,hr.2.2.2⟩

theorem index_eq_owner_local {n g k : ℕ} {rs : List Record}
    (hk : k < (items n g rs).length) :
    k=count n g rs (labelAt n g rs k).owner+localA n g rs k := by
  obtain ⟨s,hs,j,hj,rfl⟩ := items_index hk
  rw [localA,ownerRecord,items_getD hs hj]
  dsimp only [Label.owner,Label.position]
  omega

theorem localA_lt {n g k : ℕ} {rs : List Record}
    (hk : k < (items n g rs).length) :
    localA n g rs k < bandLength n g (ownerRecord n g rs k).a := by
  have hh := at_bounds hk
  unfold localA bandLength
  omega

theorem at_injective {n g : ℕ} {rs : List Record} {i j : ℕ}
    (hi : i < (items n g rs).length) (hj : j < (items n g rs).length)
    (he : labelAt n g rs i=labelAt n g rs j) : i=j := by
  have hi' := index_eq_owner_local hi
  have hj' := index_eq_owner_local hj
  rw [localA,ownerRecord,he] at hi'
  rw [localA,ownerRecord] at hj'
  omega

theorem values_getD {n g k : ℕ} {rs : List Record} (f : ℕ → ℤ)
    (hk : k < (items n g rs).length) :
    (values f (items n g rs)).getD k 0=f (labelAt n g rs k).position := by
  unfold values labelAt
  rw [List.getD_map_of_lt _ hk default 0]

theorem values_getD_owner {n g s j : ℕ} {rs : List Record} (f : ℕ → ℤ)
    (hs : s < rs.length) (hj : j < (row n g s (rs.getD s default)).length) :
    (values f (items n g rs)).getD (count n g rs s+j) 0=
      f (BandPartition.start g (rs.getD s default).a+j) := by
  rw [values_getD f (index_lt_items hs hj),items_getD hs hj]

theorem Stored.read {μ : ℕ → ℤ} {vals owners positions n g k : ℕ}
    {rs : List Record} {f : ℕ → ℤ}
    (H : Stored μ vals owners positions f (items n g rs))
    (hk : k < (items n g rs).length) :
    μ (vals+k)=f (labelAt n g rs k).position ∧
      μ (owners+k)=((labelAt n g rs k).owner : ℤ) ∧
      μ (positions+k)=((labelAt n g rs k).position : ℤ) := by
  constructor
  · exact (H.valueRows.getD (by rw [values_length]; exact hk) 0).trans (values_getD f hk)
  · constructor
    · have hh := H.ownerRows.getD (by rw [ownerLabels_length]; exact hk) 0
      dsimp only [ownerLabels] at hh
      rw [List.getD_map_of_lt _ hk default 0] at hh
      exact hh
    · have hh := H.positionRows.getD (by rw [positionLabels_length]; exact hk) 0
      dsimp only [positionLabels] at hh
      rw [List.getD_map_of_lt _ hk default 0] at hh
      exact hh

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.BandRawAProduct (from Submission/Submission/ThreeSum/BandRawAProduct.lean) -/

/-!
# Each physical A incidence retains exactly its owner's B/C product

The products in this file are mathematical counting domains. The actual
catalog is still constructed by the verified quadratic owner loop and
linear band copies. Distinct owner products are disjoint because their
physical A incidence indices differ, even when their values coincide.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows Finset
open scoped BigOperators

set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

def aIndices (n g : ℕ) (rs : List Record) (s : ℕ) : Finset ℕ :=
  (range (row n g s (rs.getD s default)).length).image (fun j => count n g rs s+j)

def bandPositions (n g a : ℕ) : Finset ℕ :=
  (range (bandLength n g a)).image (fun j => BandPartition.start g a+j)

def ownerProduct (nA nB nC g : ℕ) (rs : List Record) (s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  aIndices nA g rs s ×ˢ (bandPositions nB g (rs.getD s default).b ×ˢ
    bandPositions nC g (rs.getD s default).c)

def allProducts (nA nB nC g : ℕ) (rs : List Record) : Finset (ℕ × ℕ × ℕ) :=
  (range rs.length).biUnion (ownerProduct nA nB nC g rs)

theorem bandLength_eq_score_length (n g a : ℕ) :
    bandLength n g a=BandWeightedScore.length n g a :=
  (BandWeightedScore.length_eq_partition n g a).symm

theorem mem_aIndices {n g s k : ℕ} {rs : List Record} :
    k ∈ aIndices n g rs s ↔
      ∃ j < (row n g s (rs.getD s default)).length, k=count n g rs s+j := by
  constructor
  · intro hk
    obtain ⟨j,hj,he⟩ := mem_image.mp hk
    exact ⟨j,mem_range.mp hj,he.symm⟩
  · rintro ⟨j,hj,he⟩
    exact mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩

theorem mem_aIndices_iff_owner {n g s k : ℕ} {rs : List Record} (hs : s < rs.length) :
    k ∈ aIndices n g rs s ↔
      k < (items n g rs).length ∧ (labelAt n g rs k).owner=s := by
  constructor
  · intro hk
    obtain ⟨j,hj,rfl⟩ := mem_aIndices.mp hk
    exact ⟨index_lt_items hs hj,by rw [items_getD hs hj]⟩
  · rintro ⟨hk,ho⟩
    obtain ⟨t,ht,j,hj,he⟩ := items_index hk
    have heLabel := items_getD ht hj
    rw [← he] at heLabel
    have hts : t=s := by simpa only [heLabel] using ho
    subst t
    exact mem_aIndices.mpr ⟨j,hj,he⟩

theorem mem_bandPositions {n g a p : ℕ} :
    p ∈ bandPositions n g a ↔
      BandPartition.start g a ≤ p ∧ p < BandPartition.stop n g a := by
  constructor
  · intro hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have hj' : j < bandLength n g a := mem_range.mp hj
    unfold bandLength at hj'
    omega
  · rintro ⟨hs,he⟩
    exact mem_image.mpr ⟨p-BandPartition.start g a,
      mem_range.mpr (by unfold bandLength; omega),by omega⟩

theorem bandPositions_lt {n g a p : ℕ} (hp : p ∈ bandPositions n g a) : p < n :=
  (mem_bandPositions.mp hp).2.trans_le (BandPartition.stop_le n g a)

theorem mem_ownerProduct {nA nB nC g s : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (hs : s < rs.length) :
    t ∈ ownerProduct nA nB nC g rs s ↔
      t.1 < (items nA g rs).length ∧ (labelAt nA g rs t.1).owner=s ∧
        t.2.1 ∈ bandPositions nB g (rs.getD s default).b ∧
        t.2.2 ∈ bandPositions nC g (rs.getD s default).c := by
  simp only [ownerProduct,mem_product,mem_aIndices_iff_owner hs,and_assoc]

theorem ownerProduct_disjoint {nA nB nC g s t : ℕ} {rs : List Record}
    (hs : s < rs.length) (ht : t < rs.length) (hst : s ≠ t) :
    Disjoint (ownerProduct nA nB nC g rs s) (ownerProduct nA nB nC g rs t) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hs' := (mem_ownerProduct hs).mp hx
  have ht' := (mem_ownerProduct ht).mp hy
  exact hst (hs'.2.1.symm.trans ht'.2.1)

theorem mem_allProducts {nA nB nC g : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ} :
    t ∈ allProducts nA nB nC g rs ↔
      t.1 < (items nA g rs).length ∧
        t.2.1 ∈ bandPositions nB g (ownerRecord nA g rs t.1).b ∧
        t.2.2 ∈ bandPositions nC g (ownerRecord nA g rs t.1).c := by
  constructor
  · intro ht
    obtain ⟨s,hs,hp⟩ := mem_biUnion.mp ht
    obtain ⟨hi,ho,hb,hc⟩ := (mem_ownerProduct (mem_range.mp hs)).mp hp
    refine ⟨hi,?_,?_⟩
    · simpa only [ownerRecord,ho] using hb
    · simpa only [ownerRecord,ho] using hc
  · rintro ⟨hi,hb,hc⟩
    have hs := (at_bounds hi).1
    apply mem_biUnion.mpr
    refine ⟨(labelAt nA g rs t.1).owner,mem_range.mpr hs,?_⟩
    exact (mem_ownerProduct hs).mpr ⟨hi,rfl,hb,hc⟩

theorem sum_aIndices (F : ℕ → ℕ) (n g : ℕ) (rs : List Record) (s : ℕ) :
    (∑ k ∈ aIndices n g rs s, F k)=
      ∑ j ∈ range (row n g s (rs.getD s default)).length, F (count n g rs s+j) := by
  unfold aIndices
  exact sum_image (fun i _ j _ he => by omega)

theorem sum_bandPositions (F : ℕ → ℕ) (n g a : ℕ) :
    (∑ p ∈ bandPositions n g a, F p)=
      ∑ j ∈ range (bandLength n g a), F (BandPartition.start g a+j) := by
  unfold bandPositions
  exact sum_image (fun i _ j _ he => by omega)

theorem sum_ownerProduct (F : (ℕ × ℕ × ℕ) → ℕ) (nA nB nC g : ℕ)
    (rs : List Record) (s : ℕ) :
    (∑ t ∈ ownerProduct nA nB nC g rs s, F t)=
      ∑ i ∈ range (row nA g s (rs.getD s default)).length,
        ∑ j ∈ range (bandLength nB g (rs.getD s default).b),
          ∑ k ∈ range (bandLength nC g (rs.getD s default).c),
            F (count nA g rs s+i,
              BandPartition.start g (rs.getD s default).b+j,
              BandPartition.start g (rs.getD s default).c+k) := by
  rw [ownerProduct,sum_product,sum_aIndices]
  apply sum_congr rfl
  intro i hi
  rw [sum_product,sum_bandPositions]
  apply sum_congr rfl
  intro j hj
  exact sum_bandPositions _ _ _ _

theorem sum_allProducts (F : (ℕ × ℕ × ℕ) → ℕ) (nA nB nC g : ℕ)
    (rs : List Record) :
    (∑ t ∈ allProducts nA nB nC g rs, F t)=
      ∑ s ∈ range rs.length, ∑ t ∈ ownerProduct nA nB nC g rs s, F t := by
  unfold allProducts
  apply sum_biUnion
  intro s hs t ht hst
  exact ownerProduct_disjoint (mem_range.mp hs) (mem_range.mp ht) hst

/-- Every relevant original owner contributes all coordinates of its
actual band product. The returned A index is the physical flattened one. -/
theorem relevant_product_complete {A B C : BandEnumeration.Family}
    {nA nB nC g pA pB pC : ℕ} (t : BandEnumeration.Triple A B C)
    (ht : BandEnumeration.relevant A B C t)
    (ha : BandPartition.start g t.1.val ≤ pA ∧ pA < BandPartition.stop nA g t.1.val)
    (hb : BandPartition.start g t.2.1.val ≤ pB ∧ pB < BandPartition.stop nB g t.2.1.val)
    (hc : BandPartition.start g t.2.2.val ≤ pC ∧ pC < BandPartition.stop nC g t.2.2.val) :
    ∃ k < (items nA g (records A B C)).length,
      labelAt nA g (records A B C) k=⟨slot A B C (BandEnumeration.owner A B C t),pA⟩ ∧
      (k,pB,pC) ∈ ownerProduct nA nB nC g (records A B C)
        (slot A B C (BandEnumeration.owner A B C t)) := by
  have hlabel := owner_covers t ht ha.1 ha.2
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hlabel
  have heLabel : labelAt nA g (records A B C) k=
      ⟨slot A B C (BandEnumeration.owner A B C t),pA⟩ := by
    rw [labelAt,List.getD_eq_getElem _ _ hk,he]
  have hs : slot A B C (BandEnumeration.owner A B C t) < (records A B C).length := by
    rw [records_length]
    exact slot_lt A B C _
  have hr := BandCandidateRows.owner_covers A B C t ht
  refine ⟨k,hk,heLabel,(mem_ownerProduct hs).mpr ⟨hk,?_,?_,?_⟩⟩
  · rw [heLabel]
  · apply mem_bandPositions.mpr
    simpa only [hr,fromTriple] using hb
  · apply mem_bandPositions.mpr
    simpa only [hr,fromTriple] using hc

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.BandRawAScore (from Submission/Submission/ThreeSum/BandRawAScore.lean) -/

/-!
# The aggregate prime score is the exact physical incidence-product score

The executable A catalog supplies the first-coordinate values. Its owner
metadata supplies the B/C slices. Thus the mathematical score summed by
the actual prime selector counts this same domain with all multiplicities.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows Finset
open scoped BigOperators

set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

def valueAt (n g : ℕ) (rs : List Record) (A : ℕ → ℤ) (i : ℕ) : ℤ :=
  (values A (items n g rs)).getD i 0

theorem valueAt_owner {n g s j : ℕ} {rs : List Record} (A : ℕ → ℤ)
    (hs : s < rs.length) (hj : j < (row n g s (rs.getD s default)).length) :
    valueAt n g rs A (count n g rs s+j)=A (BandPartition.start g (rs.getD s default).a+j) :=
  values_getD_owner A hs hj

theorem owner_weightedFalseCount (primes : ℕ → ℕ) (aux q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) {s : ℕ} (hs : s < rs.length) :
    Arithmetic.weightedFalseCount (ownerProduct nA nB nC g rs s)
      (ModuloCounts.difference (valueAt nA g rs A) B C)
      (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux)) q=
      BandWeightedScore.block primes aux q nA nB nC g A B C (rs.getD s default) := by
  unfold Arithmetic.weightedFalseCount
  rw [sum_ownerProduct]
  unfold BandWeightedScore.block
  by_cases hf : (rs.getD s default).flag=1
  · simp only [if_pos hf,WeightedScore.score,Arithmetic.weightedFalseCount,
      ModuloCounts.triples,sum_product]
    have hrow : (row nA g s (rs.getD s default)).length=
        BandWeightedScore.length nA g (rs.getD s default).a := by
      rw [row_length,if_pos hf,bandLength_eq_score_length]
    rw [hrow]
    simp_rw [bandLength_eq_score_length]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    have hi' : i < (row nA g s (rs.getD s default)).length := by
      rw [hrow]
      exact mem_range.mp hi
    simp only [ModuloCounts.difference,valueAt_owner A hs hi',BandPartition.start]
    rfl
  · simp only [if_neg hf,row_length,range_zero,sum_empty]

theorem all_weightedFalseCount (primes : ℕ → ℕ) (aux q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) :
    Arithmetic.weightedFalseCount (allProducts nA nB nC g rs)
      (ModuloCounts.difference (valueAt nA g rs A) B C)
      (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux)) q=
      BandWeightedScore.score primes aux q nA nB nC g A B C rs := by
  unfold Arithmetic.weightedFalseCount
  rw [sum_allProducts]
  unfold BandWeightedScore.score BandWeightedScore.partialScore
  apply sum_congr rfl
  intro s hs
  exact owner_weightedFalseCount primes aux q nA nB nC g A B C rs (mem_range.mp hs)

theorem aIndices_card (n g : ℕ) (rs : List Record) (s : ℕ) :
    (aIndices n g rs s).card=(row n g s (rs.getD s default)).length := by
  unfold aIndices
  rw [card_image_of_injective _ (by intro i j he; exact Nat.add_left_cancel he),card_range]

theorem bandPositions_card (n g a : ℕ) :
    (bandPositions n g a).card=bandLength n g a := by
  unfold bandPositions
  rw [card_image_of_injective _ (by intro i j he; exact Nat.add_left_cancel he),card_range]

theorem ownerProduct_card (nA nB nC g : ℕ) (rs : List Record) (s : ℕ) :
    (ownerProduct nA nB nC g rs s).card=
      (row nA g s (rs.getD s default)).length*
        bandLength nB g (rs.getD s default).b*bandLength nC g (rs.getD s default).c := by
  simp only [ownerProduct,card_product,aIndices_card,bandPositions_card,Nat.mul_assoc]

theorem ownerProduct_card_le (nA nB nC g : ℕ) (rs : List Record) (s : ℕ) :
    (ownerProduct nA nB nC g rs s).card ≤ g^3 := by
  rw [ownerProduct_card]
  calc
    _ ≤ g*g*g := Nat.mul_le_mul (Nat.mul_le_mul (row_length_le ..)
      (BandPartition.length_le ..)) (BandPartition.length_le ..)
    _ = _ := by ring

theorem allProducts_card_le (nA nB nC g : ℕ) (rs : List Record) :
    (allProducts nA nB nC g rs).card ≤ rs.length*g^3 := by
  calc
    _ = ∑ t ∈ allProducts nA nB nC g rs, (1 : ℕ) := by simp
    _ = ∑ s ∈ range rs.length, (ownerProduct nA nB nC g rs s).card := by
      rw [sum_allProducts]
      simp
    _ ≤ ∑ _s ∈ range rs.length, g^3 := sum_le_sum fun s _ => ownerProduct_card_le nA nB nC g rs s
    _ = _ := by simp

/-- The weighted score bound applies directly to the physical owner domain. -/
theorem physical_weighted_bound (primes : ℕ → ℕ) (aux q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record)
    (hprime : ∀ i < aux, Nat.Prime (primes i))
    (hinj : ∀ i < aux, ∀ j < aux, primes i=primes j → i=j) :
    Arithmetic.weightedFalseCount (allProducts nA nB nC g rs)
      (ModuloCounts.difference (valueAt nA g rs A) B C)
      (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux)) q ≤ rs.length*(aux*g^3) := by
  rw [all_weightedFalseCount]
  exact BandWeightedScore.score_bound primes aux q nA nB nC g A B C rs hprime hinj

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.BandPrimeScales (from Submission/Submission/ThreeSum/BandPrimeScales.lean) -/

/-!
# Finite scale guarantees for the executed physical-owner modulus

These theorems instantiate the previously proved size-only mass bounds with
the common modulus actually constructed from the candidate record array.
The weighted count is over physical A incidences and their own B/C bands.
-/

namespace ThreeSum.BandPrimeScales

open BandCandidateRows Scales BandScales CostLedger

set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

def modulus (n nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  LightBandPrimeConstruction.modulus (primeWindow n) nA nB nC (bandSize n)
    A B C rs (primeDepth radix n)

def score (n q nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  BandWeightedScore.score (LightPrimePool.prime (primeWindow n))
    (LightPrimePool.size (primeWindow n)) q nA nB nC (bandSize n) A B C rs

def physicalMass (n q nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) : ℕ :=
  Arithmetic.weightedFalseCount (BandRawA.allProducts nA nB nC (bandSize n) rs)
    (ModuloCounts.difference (BandRawA.valueAt nA (bandSize n) rs A) B C)
    (Auxiliary.moduli (WeightedScore.auxiliarySet (LightPrimePool.prime (primeWindow n))
      (LightPrimePool.size (primeWindow n)))) q

theorem physicalMass_eq_score (n q nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    physicalMass n q nA nB nC A B C rs=score n q nA nB nC A B C rs :=
  BandRawA.all_weightedFalseCount _ _ _ _ _ _ _ _ _ _ _

theorem modulus_bounds (n nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    primeWindow n^primeDepth radix n ≤ modulus n nA nB nC A B C rs ∧
      modulus n nA nB nC A B C rs ≤ (4*primeWindow n)^primeDepth radix n :=
  LightBandPrimeConstruction.modulus_bounds A B C rs _ (by have := primeWindow_ge_two n; omega)

/-- The integer guard used by the three-lift residue construction. -/
theorem modulus_guard {n nA nB nC : ℕ} (A B C : ℕ → ℤ) (rs : List Record)
    (hR : 4 ≤ radix n) : 4*modulus n nA nB nC A B C rs ≤ radix n :=
  (Nat.mul_le_mul_left 4 (modulus_bounds n nA nB nC A B C rs).2).trans
    (primeDepth_upper radix hR)

theorem modulus_loss (n nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    radix n ≤ primeLoss radix n*modulus n nA nB nC A B C rs :=
  primeDepth_loss_bound radix (modulus_bounds n nA nB nC A B C rs).1

/-- Every candidate and auxiliary product fits the existing arithmetic cap. -/
theorem resource_modulus_bound {n : ℕ} (hR : 4 ≤ radix n) :
    (4*primeWindow n)^(primeDepth radix n+1) ≤ ArithmeticStageBounds.maxMod n := by
  have hh := primeDepth_upper radix hR
  have hp : (4*primeWindow n)^primeDepth radix n ≤ radix n := by omega
  rw [pow_succ]
  exact Nat.mul_le_mul hp (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _)

theorem score_contraction {k n nA nB nC : ℕ} (A B C : ℕ → ℤ) (rs : List Record)
    (hA : ∀ i < nA, |A i| ≤ (n^k : ℤ))
    (hB : ∀ i < nB, |B i| ≤ (n^k : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (n^k : ℤ)) :
    candidateCount n^primeDepth radix n * score n (modulus n nA nB nC A B C rs) nA nB nC A B C rs ≤
      divisorBudget k n^primeDepth radix n * score n 1 nA nB nC A B C rs := by
  have hh := LightBandPrimeConstruction.modulus_score_bound (y := primeWindow n)
    (g := bandSize n) (U := n^k) A B C rs (primeDepth radix n)
    (by have := primeWindow_ge_two n; omega)
    (by simpa only [Nat.cast_pow] using hA)
    (by simpa only [Nat.cast_pow] using hB)
    (by simpa only [Nat.cast_pow] using hC)
  simpa only [LightPrimePool.size_eq_card,candidateCount,divisorBudget,score,modulus] using hh

theorem initial_score_bound {n nA nB nC : ℕ} (A B C : ℕ → ℤ) (rs : List Record)
    (hcount : rs.length ≤ 3*bandCount n^2) :
    score n 1 nA nB nC A B C rs ≤ candidateCount n*MassScales.rawTripleBound n := by
  have hh := BandWeightedScore.score_bound (LightPrimePool.prime (primeWindow n))
    (LightPrimePool.size (primeWindow n)) 1 nA nB nC (bandSize n) A B C rs
    (fun _ hi => (LightPrimePool.prime_spec hi).1)
    (fun _ hi _ hj heq => LightPrimePool.prime_injective hi hj heq)
  calc
    _ ≤ rs.length*(LightPrimePool.size (primeWindow n)*bandSize n^3) := hh
    _ ≤ (3*bandCount n^2)*(LightPrimePool.size (primeWindow n)*bandSize n^3) :=
      Nat.mul_le_mul_right _ hcount
    _ = _ := by rw [LightPrimePool.size_eq_card]; unfold candidateCount MassScales.rawTripleBound; ring

theorem score_loss {k n nA nB nC : ℕ} (A B C : ℕ → ℤ) (rs : List Record)
    (hbudget : divisorBudget k n*primeWindow n ≤
      candidateCount n*(4*(k+2)*(inputBits n+1)))
    (hA : ∀ i < nA, |A i| ≤ (n^k : ℤ))
    (hB : ∀ i < nB, |B i| ≤ (n^k : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (n^k : ℤ)) :
    modulus n nA nB nC A B C rs*score n (modulus n nA nB nC A B C rs) nA nB nC A B C rs ≤
      scoreLoss k n*score n 1 nA nB nC A B C rs := by
  have hpos : 0 < (PrimeDensity.candidates (primeWindow n)).card := by
    rw [← LightPrimePool.size_eq_card]
    exact LightPrimePool.size_pos (by have := primeWindow_ge_two n; omega)
  exact scoreLoss_finite_bound hpos hbudget (score_contraction A B C rs hA hB hC)
    (modulus_bounds n nA nB nC A B C rs).2

/-- The concrete owner-domain false mass has the existing subquadratic
majorant; the baseline uses the quadratic owner catalog and cubic band size. -/
theorem physical_false_mass_le {k n nA nB nC : ℕ} (A B C : ℕ → ℤ) (rs : List Record)
    (hcount : rs.length ≤ 3*bandCount n^2)
    (hbudget : divisorBudget k n*primeWindow n ≤
      candidateCount n*(4*(k+2)*(inputBits n+1)))
    (hA : ∀ i < nA, |A i| ≤ (n^k : ℤ))
    (hB : ∀ i < nB, |B i| ≤ (n^k : ℤ))
    (hC : ∀ i < nC, |C i| ≤ (n^k : ℤ)) :
    (physicalMass n (modulus n nA nB nC A B C rs) nA nB nC A B C rs : ℝ) ≤
      MassScales.falseMajorant k n := by
  rw [physicalMass_eq_score]
  exact MassScales.false_mass_le (score_loss A B C rs hbudget hA hB hC)
    (initial_score_bound A B C rs hcount) (modulus_loss n nA nB nC A B C rs)

/-- The numerical density premise is supplied by the verified prime theorem,
uniformly over all input arrays and candidate records of the given size. -/
theorem physical_false_mass_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record),
      rs.length ≤ 3*bandCount n^2 →
      (∀ i < nA, |A i| ≤ (n^k : ℤ)) →
      (∀ i < nB, |B i| ≤ (n^k : ℤ)) →
      (∀ i < nC, |C i| ≤ (n^k : ℤ)) →
      (physicalMass n (modulus n nA nB nC A B C rs) nA nB nC A B C rs : ℝ) ≤
        MassScales.falseMajorant k n := by
  filter_upwards [actual_divisor_budget k] with n hbudget
  intro nA nB nC A B C rs hcount hA hB hC
  exact physical_false_mass_le A B C rs hcount hbudget hA hB hC

end ThreeSum.BandPrimeScales
end

section
/-! unit: Submission.ThreeSum.BandPrimeCosts (from Submission/Submission/ThreeSum/BandPrimeCosts.lean) -/

/-!
# Charge the executed common-prime setup

The bound includes the generated pool, every aggregate candidate minimum,
all original band-score calls, and the computed chain depth. The size-only
budget uses the same quadratic owner bound as the physical mass theorem.
-/

namespace ThreeSum.BandPrimeCosts

open Scales BandScales CostLedger ArithmeticStageBounds

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def unit (p g U : ℕ) : ℕ :=
  LightModuloCounts.time p g g g U+LightWeightedScore.jointTime p+1000

theorem unit_ge (p g U : ℕ) : 1000 ≤ unit p g U := by unfold unit; omega

theorem cell_time_le (p g s U : ℕ) :
    LightBandWeightedScoreCell.time p g s U ≤ (s+1)*unit p g U := by
  unfold LightBandWeightedScoreCell.time LightBandWeightedScoreSlice.time
    LightWeightedScore.runtimeTime LightWeightedScore.time unit
  nlinarith

theorem aggregate_time_le (p g R s U : ℕ) :
    LightBandWeightedScore.time p g R s U ≤ 2*(R+1)*(s+1)*unit p g U := by
  have hc := Nat.mul_le_mul_left R (Nat.add_le_add_right (cell_time_le p g s U) 100)
  have hv : 1000 ≤ (s+1)*unit p g U :=
    (unit_ge p g U).trans (Nat.le_mul_of_pos_left _ (by omega))
  calc
    _ ≤ R*((s+1)*unit p g U+100)+50 := Nat.add_le_add_right hc 50
    _ ≤ R*(2*((s+1)*unit p g U))+(s+1)*unit p g U := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left; omega
      · omega
    _ ≤ 2*(R+1)*((s+1)*unit p g U) := by nlinarith
    _ = _ := by ring

theorem minimum_time_le (p g R s U : ℕ) :
    LightBandPrimeMinimum.time p g R s U ≤ 3*(R+1)*(s+1)^2*unit p g U := by
  have hv : 1000 ≤ (R+1)*(s+1)*unit p g U :=
    (unit_ge p g U).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hh := aggregate_time_le p g R s U
  calc
    _ = (s+1)*(LightBandWeightedScore.time p g R s U+140) := by
      unfold LightBandPrimeMinimum.time; ring
    _ ≤ (s+1)*(3*((R+1)*(s+1)*unit p g U)) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ = _ := by ring

def core (p g R s U : ℕ) : ℕ := (R+1)*(s+1)^2*unit p g U

theorem core_ge (p g R s U : ℕ) : 1000 ≤ core p g R s U := by
  have hp : 0 < (R+1)*(s+1)^2 := by positivity
  exact (unit_ge p g U).trans (Nat.le_mul_of_pos_left _ hp)

theorem chain_time_le (p g R s U levels : ℕ) :
    LightBandPrimeChain.time p g R s U levels ≤ 4*(levels+1)*core p g R s U := by
  have hm : LightBandPrimeMinimum.time p g R s U ≤ 3*core p g R s U := by
    simpa only [core,Nat.mul_assoc] using minimum_time_le p g R s U
  have hh := Nat.mul_le_mul_left levels (Nat.add_le_add_right hm 140)
  have hc := core_ge p g R s U
  unfold LightBandPrimeChain.time
  nlinarith

theorem setup_time_le (p g R M y U : ℕ) :
    LightBandPrimeSetup.time p g R M y U ≤ LightPrimePool.time y+
      5*(LightBandPrimeDepth.depth M y+1)*(R+1)*(LightPrimePool.size y+1)^2*unit p g U := by
  have hc := chain_time_le p g R (LightPrimePool.size y) U (LightBandPrimeDepth.depth M y)
  have hg := core_ge p g R (LightPrimePool.size y) U
  have hh : LightBandPrimeDepth.time M y+
      LightBandPrimeChain.time p g R (LightPrimePool.size y) U (LightBandPrimeDepth.depth M y)+240 ≤
      5*(LightBandPrimeDepth.depth M y+1)*core p g R (LightPrimePool.size y) U := by
    unfold LightBandPrimeDepth.time
    nlinarith
  unfold LightBandPrimeSetup.time LightBandPrimeConstruction.time
  simp only [core,Nat.mul_assoc] at hh ⊢
  omega

theorem pool_time_le (y : ℕ) : LightPrimePool.time y ≤ 100000*(y+1)^3 := by
  have hl : Nat.log 2 (4*y+1) ≤ 4*y+1 := Nat.log_le_self _ _
  have hn : 4*y-2 ≤ 4*y := Nat.sub_le _ _
  have ht := Nat.mul_le_mul hn
    (show LightResidues.residueBudget (4*y)+70 ≤ 43*(4*y+2)+104 by
      unfold LightResidues.residueBudget; omega)
  have hp := Nat.mul_le_mul_left (3*y) (Nat.add_le_add_right ht 170)
  calc
    _ ≤ 3*y*(4*y*(43*(4*y+2)+104)+170)+100 := by
      unfold LightPrimePool.time LightPrimality.time
      simpa only [Nat.add_assoc,show 70+100=170 by decide] using Nat.add_le_add_right hp 100
    _ ≤ _ := by nlinarith [Nat.zero_le (y^3)]

theorem unit_le_budget {n : ℕ} (k : ℕ) (hn : 0 < n) :
    unit (maxMod n) (bandSize n) (n^k) ≤ 3*perTripleBudget k n := by
  have hc := invocation_le_budget (p := maxMod n) k hn le_rfl le_rfl le_rfl le_rfl
  have hp := (KaratsubaInterface.le_capacity (maxMod n)).trans (ModuloCosts.capacity_le_roundedPower (maxMod n))
  have hl : Nat.log 2 (maxMod n+1) ≤ maxMod n+1 := Nat.log_le_self _ _
  have hj : LightWeightedScore.jointTime (maxMod n) ≤ perTripleBudget k n := by
    unfold LightWeightedScore.jointTime LightResidues.residueBudget perTripleBudget
    omega
  have hlarge : 1000 ≤ perTripleBudget k n := by unfold perTripleBudget; omega
  unfold unit
  omega

def timeBudget (k n : ℕ) : ℕ := LightPrimePool.time (primeWindow n)+
  15*(primeDepth radix n+1)*(3*bandCount n^2+1)*
    (LightPrimePool.size (primeWindow n)+1)^2*perTripleBudget k n

theorem setup_time_le_budget {n R : ℕ} (k : ℕ) (hn : 0 < n)
    (hR : R ≤ 3*bandCount n^2) :
    LightBandPrimeSetup.time (maxMod n) (bandSize n) R (radix n) (primeWindow n) (n^k) ≤
      timeBudget k n := by
  have ht := setup_time_le (maxMod n) (bandSize n) R (radix n) (primeWindow n) (n^k)
  rw [LightBandPrimeDepth.depth_eq_primeDepth] at ht
  refine ht.trans ?_
  unfold timeBudget
  apply Nat.add_le_add_left
  calc
    _ ≤ 5*(primeDepth radix n+1)*(3*bandCount n^2+1)*
        (LightPrimePool.size (primeWindow n)+1)^2*(3*perTripleBudget k n) := by
      gcongr
      exact unit_le_budget k hn
    _ = _ := by ring

end ThreeSum.BandPrimeCosts
end

section
/-! unit: Submission.ThreeSum.BandPrimeCostBounds (from Submission/Submission/ThreeSum/BandPrimeCostBounds.lean) -/

/-!
# Exponent bound for the actual common-prime setup budget

The candidate pool and number of minimum rounds contribute only a
subpolynomial factor. This proves the arithmetic term for the executed
aggregate program; it does not assert completion of the whole solver.
-/

namespace ThreeSum.BandPrimeCosts

open Filter Real Scales BandScales CostLedger Parameters StageBounds HierarchyScales
  ArithmeticStageBounds
open scoped Topology

set_option maxHeartbeats 1400000

noncomputable section

theorem primeDepth_powerBound : PowerBound (primeDepth radix) 0 := by
  apply PowerBound.of_rate
  apply squeeze_zero' _ _ primeDepth_log_ratio_tendsto_zero
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_nonneg (Real.log_natCast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hn))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (Real.log_le_self (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hn))

theorem pool_time_powerBound : PowerBound (fun n => LightPrimePool.time (primeWindow n)) 0 := by
  have hh := (PowerBound.const 100000).mul
    ((window_powerBound.add_same (PowerBound.const 1)).pow 3)
  have hh' : PowerBound (fun n => 100000*(primeWindow n+1)^3) 0 := by
    simpa only [mul_zero,zero_add] using hh
  exact powerBound_mono hh' (Eventually.of_forall fun n => pool_time_le (primeWindow n))

theorem prime_size_powerBound : PowerBound (fun n => LightPrimePool.size (primeWindow n)) 0 := by
  have hh := PowerBound.of_rate MassScales.candidateCount_log_rate
  change PowerBound (fun n => (PrimeDensity.candidates (primeWindow n)).card) 0 at hh
  simpa only [LightPrimePool.size_eq_card] using hh

theorem owner_count_powerBound :
    PowerBound (fun n => 3*bandCount n^2+1) (2*(1-(E+bandShift)/5)) := by
  have hc := (PowerBound.const 3).mul ((PowerBound.of_rate bandCount_log_rate).pow 2)
  have hc' : PowerBound (fun n => 3*bandCount n^2) (2*(1-(E+bandShift)/5)) := by
    simpa only [Nat.cast_ofNat,zero_add] using hc
  have he : (0 : ℝ) ≤ 2*(1-(E+bandShift)/5) := by
    have hh := E_bounds.2
    unfold bandShift
    linarith
  exact hc'.add_same ((PowerBound.const 1).mono_exponent he)

/-- Exact exponent of the size-only bound for all executed arithmetic work. -/
theorem timeBudget_powerBound (k : ℕ) :
    PowerBound (timeBudget k) (2+epsilon*(4/5-(2/5)*E-2*bandShift)) := by
  have hdepth := primeDepth_powerBound.add_same (PowerBound.const 1)
  have hsize := (prime_size_powerBound.add_same (PowerBound.const 1)).pow 2
  have hh := ((((PowerBound.const 15).mul hdepth).mul owner_count_powerBound).mul hsize).mul
    (perTriple_powerBound k)
  have heq : (0 : ℝ)+2*(1-(E+bandShift)/5)+0+(8/5)*((E+1/2)/5)=
      2+epsilon*(4/5-(2/5)*E-2*bandShift) := by unfold epsilon; ring
  norm_num only [Nat.cast_ofNat] at hh
  rw [heq] at hh
  have he : (0 : ℝ) ≤ 2+epsilon*(4/5-(2/5)*E-2*bandShift) := by
    have hh := E_bounds.2
    unfold epsilon bandShift
    linarith
  exact (pool_time_powerBound.mono_exponent he).add_same hh

theorem timeBudget_certificate (k : ℕ) : PowerBound (timeBudget k) certificateExponent :=
  (timeBudget_powerBound k).mono_exponent (all_costs_le_certificate _ (by simp [costLedger]))

theorem timeBudget_eventually_target (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (timeBudget k n : ℝ) ≤ (n : ℝ)^targetExponent := by
  have hh := (timeBudget_certificate k) (targetExponent-certificateExponent)
    (sub_pos.mpr certificate_lt_target)
  simpa only [add_sub_cancel] using hh

theorem timeBudget_endStatementBigO (k : ℕ) :
    EndStatement.BigO (timeBudget k) (981/500 : Rat) := by
  apply BudgetTime.endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using timeBudget_eventually_target k

end
end ThreeSum.BandPrimeCosts
end

section
/-! unit: Submission.ThreeSum.BandRawAFinite (from Submission/Submission/ThreeSum/BandRawAFinite.lean) -/

/-!
# Bounded finite index types for the same physical owner products

The A type is the complete flattened incidence array; B and C are the
retained sorted arrays. Coordinate transport is injective and preserves
both each owner's product and its exact weighted collision score.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows Finset
open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def coordinates {a b c : ℕ} (t : Fin a × Fin b × Fin c) : ℕ × ℕ × ℕ :=
  (t.1.val,t.2.1.val,t.2.2.val)

def finiteAIndices (n g : ℕ) (rs : List Record) (s : ℕ) :
    Finset (Fin (items n g rs).length) :=
  univ.filter fun i => i.val ∈ aIndices n g rs s

def finiteBandPositions (n g a : ℕ) : Finset (Fin n) :=
  univ.filter fun i => i.val ∈ bandPositions n g a

def finiteOwnerProduct (nA nB nC g : ℕ) (rs : List Record) (s : ℕ) :
    Finset (Fin (items nA g rs).length × Fin nB × Fin nC) :=
  finiteAIndices nA g rs s ×ˢ (finiteBandPositions nB g (rs.getD s default).b ×ˢ
    finiteBandPositions nC g (rs.getD s default).c)

def finiteAllProducts (nA nB nC g : ℕ) (rs : List Record) :
    Finset (Fin (items nA g rs).length × Fin nB × Fin nC) :=
  univ.filter fun t => coordinates t ∈ allProducts nA nB nC g rs

theorem coordinates_injective {a b c : ℕ} :
    Function.Injective (@coordinates a b c) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
  simp only [coordinates,Prod.mk.injEq] at he
  exact Prod.ext (Fin.ext he.1) (Prod.ext (Fin.ext he.2.1) (Fin.ext he.2.2))

@[simp] theorem mem_finiteAIndices {n g s : ℕ} {rs : List Record}
    {i : Fin (items n g rs).length} :
    i ∈ finiteAIndices n g rs s ↔ i.val ∈ aIndices n g rs s := by
  simp only [finiteAIndices,mem_filter,mem_univ,true_and]

@[simp] theorem mem_finiteBandPositions {n g a : ℕ} {i : Fin n} :
    i ∈ finiteBandPositions n g a ↔ i.val ∈ bandPositions n g a := by
  simp only [finiteBandPositions,mem_filter,mem_univ,true_and]

@[simp] theorem mem_finiteOwnerProduct {nA nB nC g s : ℕ} {rs : List Record}
    {t : Fin (items nA g rs).length × Fin nB × Fin nC} :
    t ∈ finiteOwnerProduct nA nB nC g rs s ↔
      coordinates t ∈ ownerProduct nA nB nC g rs s := by
  simp only [finiteOwnerProduct,ownerProduct,mem_product,mem_finiteAIndices,
    mem_finiteBandPositions,coordinates]

@[simp] theorem mem_finiteAllProducts {nA nB nC g : ℕ} {rs : List Record}
    {t : Fin (items nA g rs).length × Fin nB × Fin nC} :
    t ∈ finiteAllProducts nA nB nC g rs ↔
      coordinates t ∈ allProducts nA nB nC g rs := by
  simp only [finiteAllProducts,mem_filter,mem_univ,true_and]

theorem finiteAIndices_owner {n g s : ℕ} {rs : List Record}
    (hs : s < rs.length) {i : Fin (items n g rs).length} :
    i ∈ finiteAIndices n g rs s ↔ (labelAt n g rs i.val).owner=s := by
  rw [mem_finiteAIndices,mem_aIndices_iff_owner hs]
  simp only [i.isLt,true_and]

theorem ownerProduct_bounds {nA nB nC g s : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (hs : s < rs.length) (ht : t ∈ ownerProduct nA nB nC g rs s) :
    t.1 < (items nA g rs).length ∧ t.2.1 < nB ∧ t.2.2 < nC := by
  obtain ⟨ha,_,hb,hc⟩ := (mem_ownerProduct hs).mp ht
  exact ⟨ha,bandPositions_lt hb,bandPositions_lt hc⟩

theorem allProducts_bounds {nA nB nC g : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ allProducts nA nB nC g rs) :
    t.1 < (items nA g rs).length ∧ t.2.1 < nB ∧ t.2.2 < nC := by
  obtain ⟨ha,hb,hc⟩ := mem_allProducts.mp ht
  exact ⟨ha,bandPositions_lt hb,bandPositions_lt hc⟩

theorem finite_owner_lift {nA nB nC g s : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (hs : s < rs.length) (ht : t ∈ ownerProduct nA nB nC g rs s) :
    ∃ u ∈ finiteOwnerProduct nA nB nC g rs s, coordinates u=t := by
  obtain ⟨ha,hb,hc⟩ := ownerProduct_bounds hs ht
  refine ⟨(⟨t.1,ha⟩,⟨t.2.1,hb⟩,⟨t.2.2,hc⟩),?_,rfl⟩
  exact mem_finiteOwnerProduct.mpr ht

theorem finite_lift {nA nB nC g : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ allProducts nA nB nC g rs) :
    ∃ u ∈ finiteAllProducts nA nB nC g rs, coordinates u=t := by
  obtain ⟨ha,hb,hc⟩ := allProducts_bounds ht
  refine ⟨(⟨t.1,ha⟩,⟨t.2.1,hb⟩,⟨t.2.2,hc⟩),?_,rfl⟩
  exact mem_finiteAllProducts.mpr ht

theorem sum_finiteOwnerProduct (F : (ℕ × ℕ × ℕ) → ℕ) (nA nB nC g : ℕ)
    (rs : List Record) {s : ℕ} (hs : s < rs.length) :
    (∑ u ∈ finiteOwnerProduct nA nB nC g rs s, F (coordinates u))=
      ∑ t ∈ ownerProduct nA nB nC g rs s, F t := by
  refine sum_bij (fun u _ => coordinates u) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_finiteOwnerProduct.mp hu
  · intro u hu v hv he
    exact coordinates_injective he
  · intro t ht
    obtain ⟨u,hu,he⟩ := finite_owner_lift hs ht
    exact ⟨u,hu,he⟩
  · intro u hu
    rfl

theorem sum_finiteAllProducts (F : (ℕ × ℕ × ℕ) → ℕ) (nA nB nC g : ℕ)
    (rs : List Record) :
    (∑ u ∈ finiteAllProducts nA nB nC g rs, F (coordinates u))=
      ∑ t ∈ allProducts nA nB nC g rs, F t := by
  refine sum_bij (fun u _ => coordinates u) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_finiteAllProducts.mp hu
  · intro u hu v hv he
    exact coordinates_injective he
  · intro t ht
    obtain ⟨u,hu,he⟩ := finite_lift ht
    exact ⟨u,hu,he⟩
  · intro u hu
    rfl

theorem finiteOwner_weightedFalseCount (primes : ℕ → ℕ) (aux q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) {s : ℕ} (hs : s < rs.length) :
    Arithmetic.weightedFalseCount (finiteOwnerProduct nA nB nC g rs s)
      (fun t => C t.2.2.val-B t.2.1.val-valueAt nA g rs A t.1.val)
      (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux)) q=
      BandWeightedScore.block primes aux q nA nB nC g A B C (rs.getD s default) := by
  rw [← owner_weightedFalseCount primes aux q nA nB nC g A B C rs hs]
  unfold Arithmetic.weightedFalseCount
  exact sum_finiteOwnerProduct
    (fun t => if (q : ℤ) ∣ ModuloCounts.difference (valueAt nA g rs A) B C t then
      Arithmetic.missWeight (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux))
        (ModuloCounts.difference (valueAt nA g rs A) B C t) else 0) nA nB nC g rs hs

theorem finiteAll_weightedFalseCount (primes : ℕ → ℕ) (aux q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) :
    Arithmetic.weightedFalseCount (finiteAllProducts nA nB nC g rs)
      (fun t => C t.2.2.val-B t.2.1.val-valueAt nA g rs A t.1.val)
      (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux)) q=
      BandWeightedScore.score primes aux q nA nB nC g A B C rs := by
  rw [← all_weightedFalseCount primes aux q nA nB nC g A B C rs]
  unfold Arithmetic.weightedFalseCount
  exact sum_finiteAllProducts
    (fun t => if (q : ℤ) ∣ ModuloCounts.difference (valueAt nA g rs A) B C t then
      Arithmetic.missWeight (Auxiliary.moduli (WeightedScore.auxiliarySet primes aux))
        (ModuloCounts.difference (valueAt nA g rs A) B C t) else 0) nA nB nC g rs

theorem finiteAllProducts_eq_union (nA nB nC g : ℕ) (rs : List Record) :
    finiteAllProducts nA nB nC g rs=
      (range rs.length).biUnion (finiteOwnerProduct nA nB nC g rs) := by
  ext t
  simp only [mem_finiteAllProducts,allProducts,mem_biUnion,mem_finiteOwnerProduct]

theorem finiteOwnerProduct_disjoint {nA nB nC g s t : ℕ} {rs : List Record}
    (hs : s < rs.length) (ht : t < rs.length) (hne : s ≠ t) :
    Disjoint (finiteOwnerProduct nA nB nC g rs s) (finiteOwnerProduct nA nB nC g rs t) := by
  apply disjoint_left.mpr
  intro u hu hv
  exact disjoint_left.mp (ownerProduct_disjoint hs ht hne)
    (mem_finiteOwnerProduct.mp hu) (mem_finiteOwnerProduct.mp hv)

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.BandRawAFiniteSlices (from Submission/Submission/ThreeSum/BandRawAFiniteSlices.lean) -/

/-!
# Forward enumeration equivalences for the finite owner slices

B/C local index `j` denotes retained sorted position `band*g+j`.
The A local index denotes physical incidence `count owner+j`, carrying
its exact owner and sorted A coordinate.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

theorem local_band_mem {n g a j : ℕ} (hj : j < bandLength n g a) :
    BandPartition.start g a+j ∈ bandPositions n g a :=
  mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩

def finiteBandAt (n g a : ℕ) (j : Fin (bandLength n g a)) : Fin n :=
  ⟨BandPartition.start g a+j.val,bandPositions_lt (local_band_mem j.isLt)⟩

def finiteBandEquiv (n g a : ℕ) :
    Fin (bandLength n g a) ≃ {p : Fin n // p ∈ finiteBandPositions n g a} where
  toFun j := ⟨finiteBandAt n g a j,mem_finiteBandPositions.mpr (local_band_mem j.isLt)⟩
  invFun p := ⟨p.val.val-BandPartition.start g a,by
    have hp := mem_bandPositions.mp (mem_finiteBandPositions.mp p.property)
    unfold bandLength
    omega⟩
  left_inv j := by
    apply Fin.ext
    change BandPartition.start g a+j.val-BandPartition.start g a=j.val
    omega
  right_inv p := by
    apply Subtype.ext
    apply Fin.ext
    change BandPartition.start g a+(p.val.val-BandPartition.start g a)=p.val.val
    have hp := mem_bandPositions.mp (mem_finiteBandPositions.mp p.property)
    omega

theorem finiteBandEquiv_position (n g a : ℕ) (j : Fin (bandLength n g a)) :
    (finiteBandEquiv n g a j).val.val=BandPartition.start g a+j.val := rfl

theorem finiteBandEquiv_value (n g a : ℕ) (f : ℕ → ℤ) (j : Fin (bandLength n g a)) :
    f (finiteBandEquiv n g a j).val.val=f (BandPartition.start g a+j.val) := rfl

theorem finiteBandPositions_card (n g a : ℕ) :
    (finiteBandPositions n g a).card=bandLength n g a := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (finiteBandEquiv n g a)).symm

def finiteAAt (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length)
    (j : Fin (row n g s (rs.getD s default)).length) : Fin (items n g rs).length :=
  ⟨count n g rs s+j.val,index_lt_items hs j.isLt⟩

def finiteAEquiv (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length) :
    Fin (row n g s (rs.getD s default)).length ≃
      {p : Fin (items n g rs).length // p ∈ finiteAIndices n g rs s} where
  toFun j := ⟨finiteAAt n g rs s hs j,
    mem_finiteAIndices.mpr (mem_aIndices.mpr ⟨j.val,j.isLt,rfl⟩)⟩
  invFun p := ⟨p.val.val-count n g rs s,by
    obtain ⟨j,hj,he⟩ := mem_aIndices.mp (mem_finiteAIndices.mp p.property)
    omega⟩
  left_inv j := by
    apply Fin.ext
    change count n g rs s+j.val-count n g rs s=j.val
    omega
  right_inv p := by
    apply Subtype.ext
    apply Fin.ext
    change count n g rs s+(p.val.val-count n g rs s)=p.val.val
    obtain ⟨j,hj,he⟩ := mem_aIndices.mp (mem_finiteAIndices.mp p.property)
    omega

theorem finiteAEquiv_index (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length)
    (j : Fin (row n g s (rs.getD s default)).length) :
    (finiteAEquiv n g rs s hs j).val.val=count n g rs s+j.val := rfl

theorem finiteAEquiv_label (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length)
    (j : Fin (row n g s (rs.getD s default)).length) :
    labelAt n g rs (finiteAEquiv n g rs s hs j).val.val=
      ⟨s,BandPartition.start g (rs.getD s default).a+j.val⟩ :=
  items_getD hs j.isLt

theorem finiteAEquiv_value (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length)
    (A : ℕ → ℤ) (j : Fin (row n g s (rs.getD s default)).length) :
    valueAt n g rs A (finiteAEquiv n g rs s hs j).val.val=
      A (BandPartition.start g (rs.getD s default).a+j.val) :=
  valueAt_owner A hs j.isLt

theorem finiteAIndices_card (n g : ℕ) (rs : List Record) (s : ℕ) (hs : s < rs.length) :
    (finiteAIndices n g rs s).card=(row n g s (rs.getD s default)).length := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using
    (Fintype.card_congr (finiteAEquiv n g rs s hs)).symm

theorem finiteOwnerProduct_card (nA nB nC g : ℕ) (rs : List Record) (s : ℕ)
    (hs : s < rs.length) :
    (finiteOwnerProduct nA nB nC g rs s).card=
      (row nA g s (rs.getD s default)).length*
        bandLength nB g (rs.getD s default).b*bandLength nC g (rs.getD s default).c := by
  simp only [finiteOwnerProduct,card_product,finiteAIndices_card _ _ _ _ hs,
    finiteBandPositions_card,Nat.mul_assoc]

theorem finiteAllProducts_card (nA nB nC g : ℕ) (rs : List Record) :
    (finiteAllProducts nA nB nC g rs).card=(allProducts nA nB nC g rs).card := by
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_finiteAllProducts (fun _ => 1) nA nB nC g rs

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.BandRawAOriginal (from Submission/Submission/ThreeSum/BandRawAOriginal.lean) -/

/-!
# Exact original-value membership and equation coverage of the owner catalog

Normalized sorted coordinates remain distinct from original input
positions. The normalization membership equivalence transfers values back
to their original color classes; the color-class bridge can then recover
the required distinct original positions.
-/

namespace ThreeSum.BandRawA

open BandCandidateRows BandEnumeration BandPartition Finset
open scoped BigOperators

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def sortedRecords (A B C : List ℤ) (g : ℕ) (hg : 0 < g)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) : List Record :=
  records (family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA))
    (family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB))
    (family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC))

theorem product_values_mem {A B C : List ℤ} {g : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ allProducts A.length B.length C.length g rs) :
    valueAt A.length g rs (fun i => A.getD i 0) t.1 ∈ A ∧
      B.getD t.2.1 0 ∈ B ∧ C.getD t.2.2 0 ∈ C := by
  obtain ⟨ha,hb,hc⟩ := mem_allProducts.mp ht
  have hap := position_lt (at_mem ha)
  have hbp := bandPositions_lt hb
  have hcp := bandPositions_lt hc
  refine ⟨?_,?_,?_⟩
  · rw [valueAt,values_getD _ ha,List.getD_eq_getElem _ _ hap]
    exact List.getElem_mem hap
  · rw [List.getD_eq_getElem _ _ hbp]
    exact List.getElem_mem hbp
  · rw [List.getD_eq_getElem _ _ hcp]
    exact List.getElem_mem hcp

theorem product_original_values {originalA originalB originalC A B C : List ℤ}
    {g : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (hA : ∀ z, z ∈ A ↔ z ∈ originalA) (hB : ∀ z, z ∈ B ↔ z ∈ originalB)
    (hC : ∀ z, z ∈ C ↔ z ∈ originalC)
    (ht : t ∈ allProducts A.length B.length C.length g rs) :
    valueAt A.length g rs (fun i => A.getD i 0) t.1 ∈ originalA ∧
      B.getD t.2.1 0 ∈ originalB ∧ C.getD t.2.2 0 ∈ originalC := by
  obtain ⟨ha,hb,hc⟩ := product_values_mem ht
  exact ⟨(hA _).mp ha,(hB _).mp hb,(hC _).mp hc⟩

theorem sorted_equation_complete {A B C : List ℤ} {g : ℕ} {a b c : ℤ}
    (hg : 0 < g) (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·))
    (hsC : C.Pairwise (· < ·)) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (heq : a+b=c) :
    ∃ t ∈ allProducts A.length B.length C.length g (sortedRecords A B C g hg hsA hsB hsC),
      valueAt A.length g (sortedRecords A B C g hg hsA hsB hsC)
        (fun i => A.getD i 0) t.1=a ∧ B.getD t.2.1 0=b ∧ C.getD t.2.2 0=c := by
  obtain ⟨ia,hia,hA⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib,hib,hB⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨ic,hic,hC⟩ := List.mem_iff_getElem.mp hc
  have hAget : A.getD ia 0=a := (List.getD_eq_getElem A 0 hia).trans hA
  have hBget : B.getD ib 0=b := (List.getD_eq_getElem B 0 hib).trans hB
  have hCget : C.getD ic 0=c := (List.getD_eq_getElem C 0 hic).trans hC
  let FA := family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA)
  let FB := family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB)
  let FC := family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)
  let band : Triple FA FB FC :=
    (⟨ia/g,index_lt_size hia⟩,⟨ib/g,index_lt_size hib⟩,⟨ic/g,index_lt_size hic⟩)
  have hAband : FA.lo band.1 ≤ a ∧ a ≤ FA.hi band.1 := by
    simpa only [FA,band,Family.lo,Family.hi,hAget] using covers (fun i => A.getD i 0) A.length g hg
      (LightSortedBands.getD_strict hsA) hia
  have hBband : FB.lo band.2.1 ≤ b ∧ b ≤ FB.hi band.2.1 := by
    simpa only [FB,band,Family.lo,Family.hi,hBget] using covers (fun i => B.getD i 0) B.length g hg
      (LightSortedBands.getD_strict hsB) hib
  have hCband : FC.lo band.2.2 ≤ c ∧ c ≤ FC.hi band.2.2 := by
    simpa only [FC,band,Family.lo,Family.hi,hCget] using covers (fun i => C.getD i 0) C.length g hg
      (LightSortedBands.getD_strict hsC) hic
  have hrel : relevant FA FB FC band := Bands.exact_equation_relevant hAband hBband hCband heq
  have hap : start g band.1.val ≤ ia ∧ ia < stop A.length g band.1.val := index_bounds hg hia
  have hbp : start g band.2.1.val ≤ ib ∧ ib < stop B.length g band.2.1.val := index_bounds hg hib
  have hcp : start g band.2.2.val ≤ ic ∧ ic < stop C.length g band.2.2.val := index_bounds hg hic
  obtain ⟨k,hk,hlabel,hproduct⟩ := relevant_product_complete band hrel hap hbp hcp
  have hs : slot FA FB FC (owner FA FB FC band) < (records FA FB FC).length := by
    rw [records_length]
    exact slot_lt FA FB FC _
  have hall : (k,ib,ic) ∈ allProducts A.length B.length C.length g (records FA FB FC) :=
    mem_biUnion.mpr ⟨slot FA FB FC (owner FA FB FC band),mem_range.mpr hs,hproduct⟩
  refine ⟨(k,ib,ic),hall,?_,hBget,hCget⟩
  change valueAt A.length g (records FA FB FC) (fun i => A.getD i 0) k=a
  rw [valueAt,values_getD _ hk,hlabel]
  exact hAget

theorem original_equation_complete {originalA originalB originalC A B C : List ℤ}
    {g : ℕ} {a b c : ℤ} (hg : 0 < g)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·))
    (hA : ∀ z, z ∈ A ↔ z ∈ originalA) (hB : ∀ z, z ∈ B ↔ z ∈ originalB)
    (hC : ∀ z, z ∈ C ↔ z ∈ originalC)
    (ha : a ∈ originalA) (hb : b ∈ originalB) (hc : c ∈ originalC) (heq : a+b=c) :
    ∃ t ∈ allProducts A.length B.length C.length g (sortedRecords A B C g hg hsA hsB hsC),
      valueAt A.length g (sortedRecords A B C g hg hsA hsB hsC)
        (fun i => A.getD i 0) t.1=a ∧ B.getD t.2.1 0=b ∧ C.getD t.2.2 0=c :=
  sorted_equation_complete hg hsA hsB hsC ((hA a).mpr ha) ((hB b).mpr hb) ((hC c).mpr hc) heq

theorem original_equation_sound {originalA originalB originalC A B C : List ℤ}
    {g : ℕ} {rs : List Record} {t : ℕ × ℕ × ℕ}
    (hA : ∀ z, z ∈ A ↔ z ∈ originalA) (hB : ∀ z, z ∈ B ↔ z ∈ originalB)
    (hC : ∀ z, z ∈ C ↔ z ∈ originalC)
    (ht : t ∈ allProducts A.length B.length C.length g rs)
    (heq : valueAt A.length g rs (fun i => A.getD i 0) t.1+B.getD t.2.1 0=C.getD t.2.2 0) :
    ∃ a ∈ originalA, ∃ b ∈ originalB, ∃ c ∈ originalC, a+b=c := by
  obtain ⟨ha,hb,hc⟩ := product_original_values hA hB hC ht
  exact ⟨_,ha,_,hb,_,hc,heq⟩

end ThreeSum.BandRawA
end

section
/-! unit: Submission.ThreeSum.BlockForced (from Submission/Submission/ThreeSum/BlockForced.lean) -/

/-!
# Actual forced-prefix endpoint decompositions

Fixing completed blocks partitions each full retained tuple into its fixed
left/right subsets and its remaining left subset. The reconstruction is a
bijection, which identifies every prefix bucket sum with the subset formula.
-/

namespace ThreeSum.BlockForced

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences RawReporting RawPrefixCounts
open BlockRows BlockEncoding

section FiniteRows

variable {J L : ℕ}

def prefixLeft (I : Finset (Fin J)) (u : Fin J → Finset (Fin L)) := join I u

def prefixRight (I : Finset (Fin J)) (Q u : Fin J → Finset (Fin L)) :=
  join I fun i => Q i \ u i

def remaining (I : Finset (Fin J)) (Q : Fin J → Finset (Fin L)) := join Iᶜ Q

def suffixDomain (I : Finset (Fin J)) : Finset (Coord J L) := join Iᶜ fun _ => univ

private theorem suffix_not_prefix {I : Finset (Fin J)} {Q : Fin J → Finset (Fin L)}
    {x : Finset (Coord J L)} (hx : x ⊆ remaining I Q) {i : Fin J} (hi : i ∈ I)
    (a : Fin L) : Sigma.mk i a ∉ x := by
  intro ha
  exact (Finset.mem_compl.mp (mem_join.mp (hx ha)).1) hi

theorem forced_union (I : Finset (Fin J)) (Q u : Fin J → Finset (Fin L))
    (hu : ∀ i ∈ I, u i ⊆ Q i) (x : Finset (Coord J L)) (hx : x ⊆ remaining I Q) :
    (prefixLeft I u ∪ x) ∪ (prefixRight I Q u ∪ (remaining I Q \ x)) = flat Q := by
  ext ⟨i, a⟩
  by_cases hi : i ∈ I
  · have hn := suffix_not_prefix hx hi a
    have hs := hu i hi
    simp only [prefixLeft, prefixRight, remaining, mem_join, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_compl, mem_flat, hi, not_true_eq_false,
      true_and, false_and, or_false, false_or, hn]
    constructor
    · rintro (ha | ⟨ha, _⟩)
      · exact hs ha
      · exact ha
    · intro ha
      by_cases hau : a ∈ u i
      · exact Or.inl hau
      · exact Or.inr ⟨ha, hau⟩
  · have hs : Sigma.mk i a ∈ x → a ∈ Q i := fun ha => (mem_join.mp (hx ha)).2
    simp only [prefixLeft, prefixRight, remaining, mem_join, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_compl, mem_flat, hi, not_false_eq_true,
      true_and, false_and, or_false, false_or]
    constructor
    · rintro (ha | ⟨ha, _⟩)
      · exact hs ha
      · exact ha
    · intro ha
      by_cases hax : Sigma.mk i a ∈ x
      · exact Or.inl hax
      · exact Or.inr ⟨ha, hax⟩

theorem forced_disjoint (I : Finset (Fin J)) (Q u : Fin J → Finset (Fin L))
    (x : Finset (Coord J L)) (hx : x ⊆ remaining I Q) :
    Disjoint (prefixLeft I u ∪ x) (prefixRight I Q u ∪ (remaining I Q \ x)) := by
  apply Finset.disjoint_left.mpr
  intro ⟨i, a⟩ hL hR
  by_cases hi : i ∈ I
  · have hn := suffix_not_prefix hx hi a
    simp only [prefixLeft, prefixRight, remaining, mem_join, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_compl, hi, not_true_eq_false, true_and,
      false_and, or_false, false_or, hn] at hL hR
    exact hR.2 hL
  · simp only [prefixLeft, prefixRight, remaining, mem_join, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_compl, hi, not_false_eq_true, true_and,
      false_and, or_false, false_or] at hL hR
    exact hR.2 hL

theorem row_forced_prefix (I : Finset (Fin J)) (Q u : Fin J → Finset (Fin L))
    (x : Finset (Coord J L)) (hx : x ⊆ remaining I Q) {i : Fin J} (hi : i ∈ I) :
    row (prefixLeft I u ∪ x) i = u i := by
  ext a
  simp only [mem_row, Finset.mem_union, prefixLeft, mem_join, hi, true_and,
    suffix_not_prefix hx hi a, or_false]

theorem suffix_forced_prefix (I : Finset (Fin J)) (Q u : Fin J → Finset (Fin L))
    (x : Finset (Coord J L)) (hx : x ⊆ remaining I Q) :
    join Iᶜ (row (prefixLeft I u ∪ x)) = x := by
  ext ⟨i, a⟩
  by_cases hi : i ∈ I
  · simp only [mem_join, Finset.mem_compl, hi, not_true_eq_false, false_and,
      suffix_not_prefix hx hi a]
  · simp only [mem_join, Finset.mem_compl, hi, not_false_eq_true, true_and,
      mem_row, Finset.mem_union, prefixLeft, mem_join, false_and, false_or]

theorem forced_left_of_agreement (I : Finset (Fin J)) (u v : Fin J → Finset (Fin L))
    (hv : ∀ i ∈ I, v i = u i) :
    prefixLeft I u ∪ join Iᶜ v = flat v := by
  have he : join I u = join I v := by
    ext ⟨i, a⟩
    by_cases hi : i ∈ I
    · simp only [mem_join, hi, true_and, hv i hi]
    · simp only [mem_join, hi, false_and]
  rw [prefixLeft, he]
  exact join_union_compl I v

private theorem sdiff_of_disjoint_union {S V Q : Finset (Coord J L)}
    (hd : Disjoint S V) (hu : S ∪ V = Q) : V = Q \ S := by
  rw [← hu]
  have hd' := Finset.disjoint_left.mp hd
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  aesop

end FiniteRows

def outputRows {h J : ℕ} (q : GlobalOutput h J) : Fin J → Finset (Fin (512 * h)) :=
  fun i => (q i).2.val

def completedTuples {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) : Finset (ChoiceTuple h J) :=
  univ.filter fun t => tupleOutput t = q ∧ ∀ i ∈ I, (edge (t i)).val.1 = u i

def residual {h J : ℕ} (I : Finset (Fin J)) (t : ChoiceTuple h J) :=
  join Iᶜ fun i => (edge (t i)).val.1

theorem residual_subset {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (t : ChoiceTuple h J) (hq : tupleOutput t = q) : residual I t ⊆ remaining I (outputRows q) := by
  have hL : leftSubset t ⊆ outputSubset q := by
    rw [← hq, ← leftSubset_union_right]
    exact Finset.subset_union_left
  intro ⟨i, a⟩ hx
  obtain ⟨hi, ha⟩ := mem_join.mp hx
  apply mem_join.mpr
  refine ⟨hi, ?_⟩
  have hh := row_subset hL i
  simp only [row_leftSubset, row_outputSubset] at hh
  exact hh ha

theorem forced_left_completion {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) (t : ChoiceTuple h J)
    (ht : t ∈ completedTuples q I u) : prefixLeft I u ∪ residual I t = leftSubset t :=
  forced_left_of_agreement I u _ (Finset.mem_filter.mp ht).2.2

theorem forced_right_completion {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h)))
    (hu : ∀ i ∈ I, u i ⊆ outputRows q i) (t : ChoiceTuple h J)
    (ht : t ∈ completedTuples q I u) :
    prefixRight I (outputRows q) u ∪ (remaining I (outputRows q) \ residual I t) =
      rightSubset t := by
  have hq := (Finset.mem_filter.mp ht).2.1
  have hx := residual_subset q I t hq
  have he := sdiff_of_disjoint_union (forced_disjoint I (outputRows q) u (residual I t) hx)
    (forced_union I (outputRows q) u hu (residual I t) hx)
  rw [he, forced_left_completion q I u t ht, rightSubset_eq_sdiff, hq]
  rfl

def admissibleResiduals {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) : Finset (Finset (Coord J (512 * h))) :=
  (remaining I (outputRows q)).powerset.filter fun x =>
    LeftAllowed (outputOccurrences q) (prefixLeft I u ∪ x) ∧
    RightAllowed (outputOccurrences q)
      (prefixRight I (outputRows q) u ∪ (remaining I (outputRows q) \ x))

theorem residual_mem {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h)))
    (hu : ∀ i ∈ I, u i ⊆ outputRows q i) (t : ChoiceTuple h J)
    (ht : t ∈ completedTuples q I u) : residual I t ∈ admissibleResiduals q I u := by
  have hq := (Finset.mem_filter.mp ht).2.1
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (residual_subset q I t hq), ?_⟩
  rw [forced_left_completion q I u t ht, forced_right_completion q I u hu t ht]
  exact ⟨leftAllowed_choice t q hq, rightAllowed_choice t q hq⟩

theorem residual_injective {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) :
    Set.InjOn (residual (h := h) I) (↑(completedTuples q I u) : Set (ChoiceTuple h J)) := by
  intro s hs t ht he
  apply tuple_eq_of_output_leftSubset
  · exact (Finset.mem_filter.mp hs).2.1.trans (Finset.mem_filter.mp ht).2.1.symm
  · rw [← forced_left_completion q I u s hs, ← forced_left_completion q I u t ht, he]

theorem residual_surjective {h J : ℕ} (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) (hu : ∀ i ∈ I, u i ⊆ outputRows q i)
    (x : Finset (Coord J (512 * h))) (hx : x ∈ admissibleResiduals q I u) :
    ∃ t ∈ completedTuples q I u, residual I t = x := by
  obtain ⟨hx, hL, hR⟩ := Finset.mem_filter.mp hx
  have hxs := Finset.mem_powerset.mp hx
  let S := prefixLeft I u ∪ x
  let V := prefixRight I (outputRows q) u ∪ (remaining I (outputRows q) \ x)
  have hd : Disjoint S V := forced_disjoint I (outputRows q) u x hxs
  let t := fromSubsets (outputOccurrences q) S V hL hR hd
  have hq : tupleOutput t = q := output_fromSubsets q S V hL hR hd
    (forced_union I (outputRows q) u hu x hxs)
  have hleft : leftSubset t = S := leftSubset_fromSubsets _ _ _ _ _ _
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, ?_⟩, ?_⟩
  · intro i hi
    have he := congrArg (fun S => row S i) hleft
    simpa only [row_leftSubset, S, row_forced_prefix I (outputRows q) u x hxs hi] using he
  · change join Iᶜ (fun i => (edge (t i)).val.1) = x
    have he : (fun i => (edge (t i)).val.1) = row S := by
      funext i
      simpa only [row_leftSubset] using congrArg (fun S => row S i) hleft
    rw [he]
    exact suffix_forced_prefix I (outputRows q) u x hxs

section WeightedCounts

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

theorem completed_bucket_sum {h J : ℕ} (P d : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) (hu : ∀ i ∈ I, u i ⊆ outputRows q i) :
    (∑ t ∈ completedTuples q I u, leftBucket P B b t * rightBucket P d C c t) =
      ∑ x ∈ (remaining I (outputRows q)).powerset,
        leftWeights (outputOccurrences q) P B b (prefixLeft I u ∪ x) *
        rightWeights (outputOccurrences q) P d C c
          (prefixRight I (outputRows q) u ∪ (remaining I (outputRows q) \ x)) := by
  calc
    _ = ∑ x ∈ admissibleResiduals q I u,
        leftWeights (outputOccurrences q) P B b (prefixLeft I u ∪ x) *
        rightWeights (outputOccurrences q) P d C c
          (prefixRight I (outputRows q) u ∪ (remaining I (outputRows q) \ x)) := by
      apply Finset.sum_bij (fun t _ => residual I t)
      · exact residual_mem q I u hu
      · intro s hs t ht he
        exact residual_injective q I u hs ht he
      · intro x hx
        obtain ⟨t, ht, he⟩ := residual_surjective q I u hu x hx
        exact ⟨t, ht, he⟩
      · intro t ht
        have hq := (Finset.mem_filter.mp ht).2.1
        rw [forced_left_completion q I u t ht, forced_right_completion q I u hu t ht,
          leftWeights_choice P B b t q hq, rightWeights_choice P d C c t q hq]
    _ = _ := by
      rw [admissibleResiduals, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hL : LeftAllowed (outputOccurrences q) (prefixLeft I u ∪ x)
      · by_cases hR : RightAllowed (outputOccurrences q)
            (prefixRight I (outputRows q) u ∪ (remaining I (outputRows q) \ x))
        · simp only [hL, hR, and_self, ite_true]
        · simp only [hL, hR, and_false, ite_false, rightWeights, mul_zero]
      · simp only [hL, false_and, ite_false, leftWeights, zero_mul]

/-- The stored suffix stages evaluated by the signed subset query. -/
def transformPrefixValue {h J : ℕ} (P d : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h))) : ℤ :=
  Subset.mobius (fun z =>
    Subset.partialZeta (suffixDomain I)
      (fun S => (leftWeights (outputOccurrences q) P B b S : ℤ)) (prefixLeft I u ∪ z) *
    Subset.partialZeta (suffixDomain I)
      (fun V => (rightWeights (outputOccurrences q) P d C c V : ℤ))
      (prefixRight I (outputRows q) u ∪ z))
    (remaining I (outputRows q))

/-- This is the actual forced-prefix identity: all support, size and
reconstruction hypotheses are discharged by the concrete block encoding. -/
theorem transformPrefixValue_eq_bucket_sum {h J : ℕ} (P d : ℤ)
    (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (q : GlobalOutput h J) (I : Finset (Fin J))
    (u : Fin J → Finset (Fin (512 * h)))
    (hu : ∀ i ∈ I, u i ⊆ outputRows q i ∧ (u i).card = h) :
    transformPrefixValue P d B C b c q I u =
      (∑ t ∈ completedTuples q I u, leftBucket P B b t * rightBucket P d C c t : ℕ) := by
  have hQ : ∀ i, (outputRows q i).card = 2 * h :=
    fun i => LayerCounts.mem_vertices.mp (q i).2.property
  have he := Subset.forced_prefix_identity
    (fun S => (leftWeights (outputOccurrences q) P B b S : ℤ))
    (fun V => (rightWeights (outputOccurrences q) P d C c V : ℤ))
    (prefixLeft I u) (prefixRight I (outputRows q) u) (suffixDomain I)
    (remaining I (outputRows q)) (J * h) (J * h)
    (leftWeights_cardinality (outputOccurrences q) P B b)
    (rightWeights_cardinality (outputOccurrences q) P d C c)
    (join_disjoint_compl I u (fun _ => univ))
    (join_disjoint_compl I (fun i => outputRows q i \ u i) (fun _ => univ))
    (join_subset Iᶜ (fun _ _ => Finset.subset_univ _))
    (forced_sizes I (outputRows q) u hQ hu)
  rw [transformPrefixValue, he]
  exact_mod_cast (completed_bucket_sum P d B C b c q I u (fun i hi => (hu i hi).1)).symm

end WeightedCounts

end ThreeSum.BlockForced
end

section
/-! unit: Submission.ThreeSum.StoredReporting (from Submission/Submission/ThreeSum/StoredReporting.lean) -/

/-!
# Exact stored-subset queries for the concrete reporting tree

A malformed prefix has zero mass. Every valid prefix is evaluated by the
stored suffix-zeta stages and the signed subset formula. These values are
proved to equal the natural raw-incidence fiber counts at every tree node.
-/

namespace ThreeSum.StoredReporting

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences RawReporting RawPrefixCounts
open BlockRows BlockEncoding BlockForced

private theorem ofFn_take_eq_iff {α : Type*} {J k : ℕ} (f g : Fin J → α) :
    (List.ofFn f).take k = (List.ofFn g).take k ↔ ∀ i : Fin J, i.val < k → f i = g i := by
  constructor
  · intro he i hi
    have hh := congrArg (fun xs => xs[i.val]?) he
    simpa only [List.getElem?_take_of_lt hi, List.getElem?_ofFn, dif_pos i.isLt,
      Option.some.injEq] using hh
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
      by_cases hiJ : i < J
      · simp only [List.getElem?_ofFn, dif_pos hiJ, h ⟨i, hiJ⟩ hi]
      · simp only [List.getElem?_ofFn, dif_neg hiJ]
    · simp only [List.getElem?_take, hi, ite_false]

def prefixRows {J L : ℕ} (pre : List (Finset (Fin L))) : Fin J → Finset (Fin L) :=
  fun i => pre[i.val]?.getD ∅

theorem prefixRows_take {J L k : ℕ} (u : Fin J → Finset (Fin L)) (i : Fin J)
    (hi : i.val < k) : prefixRows ((List.ofFn u).take k) i = u i := by
  simp only [prefixRows, List.getElem?_take_of_lt hi, List.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]

theorem take_prefixRows {J L k : ℕ} (pre : List (Finset (Fin L)))
    (hp : pre.length = k) (hk : k ≤ J) : (List.ofFn (prefixRows (J := J) pre)).take k = pre := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · have hiJ : i < J := hi.trans_le hk
    have hip : i < pre.length := hp ▸ hi
    simp only [List.getElem?_take_of_lt hi, List.getElem?_ofFn, dif_pos hiJ, prefixRows,
      List.getElem?_eq_getElem hip, Option.getD_some]
  · rw [List.getElem?_take_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (by omega)]

theorem completions_eq_completedTuples {h J k : ℕ} (q : GlobalOutput h J)
    (u : Fin J → Finset (Fin (512 * h))) :
    completions q k ((List.ofFn u).take k) = completedTuples q (prefixIndices J k) u := by
  ext t
  simp only [completions, completedTuples, Finset.mem_filter, Finset.mem_univ, true_and,
    partitionWord, ofFn_take_eq_iff, mem_prefixIndices]

def ValidPrefix {h J : ℕ} (q : GlobalOutput h J) (k : ℕ)
    (pre : List (Finset (Fin (512 * h)))) : Prop :=
  pre.length = k ∧ ∀ i : Fin J, i.val < k →
    prefixRows pre i ⊆ outputRows q i ∧ (prefixRows pre i).card = h

instance {h J : ℕ} (q : GlobalOutput h J) (k : ℕ)
    (pre : List (Finset (Fin (512 * h)))) : Decidable (ValidPrefix q k pre) := by
  unfold ValidPrefix
  infer_instance

section Indices

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem positivePrefix_valid {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (pre : List (Finset (Fin (512 * h)))) (hk : k ≤ J)
    (hp : 0 < prefixQuery I w k pre) : ValidPrefix w.2.2 k pre := by
  obtain ⟨r, hr, hpre, _⟩ := (Reporting.mass_pos_iff (domain I w) word (fun _ => 1) k pre).mp hp
  have hw := (Finset.mem_filter.mp hr).2
  have hq : tupleOutput r.2.1 = w.2.2 := congrArg (fun w => w.2.2) hw
  constructor
  · rw [← hpre, List.length_take, word, partitionWord_length, Nat.min_eq_left hk]
  · intro i hi
    have hrows : prefixRows pre i = (edge (r.2.1 i)).val.1 := by
      rw [← hpre]
      exact prefixRows_take (fun j => (edge (r.2.1 j)).val.1) i hi
    rw [hrows]
    refine ⟨?_, (edge_data (edge (r.2.1 i))).1⟩
    have he : output (edge (r.2.1 i)) = outputRows w.2.2 i :=
      congrArg (fun q => (q i).2.val) hq
    rw [← he]
    exact Finset.subset_union_left

/-- A signed subset query, with the inexpensive validity and fixed A-key
checks displayed explicitly. Its natural value is established below. -/
def storedQueryValue {h J : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h)))) : ℤ :=
  if ValidPrefix w.2.2 k pre then
    if w.1 ∈ A ∧ globalModulus h J ∣
        (a w.1 % P + lift w.2.1 * P + d) - globalKey w.2.2 then
      transformPrefixValue P d B C b c w.2.2 (prefixIndices J k) (prefixRows pre)
    else 0
  else 0

theorem storedQueryValue_eq_prefixQuery {h J k : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512 * h)))) (hk : k ≤ J) :
    storedQueryValue P d A B C a b c w k pre =
      (prefixQuery (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℕ) := by
  unfold storedQueryValue
  split
  next hp =>
    have hpre := take_prefixRows (J := J) pre hp.1 hk
    have he := transformPrefixValue_eq_bucket_sum P d B C b c w.2.2
      (prefixIndices J k) (prefixRows pre) (fun i hi => hp.2 i (mem_prefixIndices.mp hi))
    rw [prefixQuery_eq_bucketPrefixMass, bucketPrefixMass]
    by_cases hkey : w.1 ∈ A ∧ globalModulus h J ∣
        (a w.1 % P + lift w.2.1 * P + d) - globalKey w.2.2
    · simp only [hkey, ite_true]
      rw [← completions_eq_completedTuples, hpre] at he
      exact he
    · simp only [hkey, ite_false, Nat.cast_zero]
  next hp =>
    have hz : prefixQuery (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k pre = 0 := by
      by_contra hn
      exact hp (positivePrefix_valid _ w pre hk (Nat.pos_of_ne_zero hn))
    simp only [hz, Nat.cast_zero]

def storedQuery {h J : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (k : ℕ) (pre : List (Finset (Fin (512 * h)))) : ℕ :=
  (storedQueryValue P d A B C a b c w k pre).toNat

theorem storedQuery_eq_prefixQuery {h J k : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512 * h)))) (hk : k ≤ J) :
    storedQuery P d A B C a b c w k pre =
      prefixQuery (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k pre := by
  rw [storedQuery, storedQueryValue_eq_prefixQuery P d A B C a b c w pre hk]
  exact Int.toNat_natCast _

private theorem frontier_congr_query {δ : Type*} (children : ℕ → List δ)
    (Q R : ℕ → List δ → ℕ) (k : ℕ)
    (h : ∀ j ≤ k, ∀ pre, Q j pre = R j pre) :
    Reporting.frontier children Q k = Reporting.frontier children R k := by
  induction k with
  | zero => simp only [Reporting.frontier, h 0 le_rfl []]
  | succ k ih =>
    simp only [Reporting.frontier]
    rw [ih (fun j hj pre => h j (by omega) pre)]
    congr 1
    funext pre
    rw [h (k + 1) le_rfl pre]

def storedFrontier {h J : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α) (k : ℕ) :=
  Reporting.frontier (children w.2.2) (storedQuery P d A B C a b c w) k

theorem storedFrontier_eq {h J k : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α) (hk : k ≤ J) :
    storedFrontier P d A B C a b c w k =
      RawReporting.frontier (rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c) w k := by
  apply frontier_congr_query
  intro j hj pre
  exact storedQuery_eq_prefixQuery P d A B C a b c w pre (hj.trans hk)

theorem storedFrontier_mem_iff {h J k : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512 * h)))) (hk : k ≤ J) :
    pre ∈ storedFrontier P d A B C a b c w k ↔
      ∃ r ∈ rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c,
        wantedOf r = w ∧ (word r).take k = pre := by
  rw [storedFrontier_eq P d A B C a b c w hk]
  exact RawReporting.mem_frontier_iff _ w hk pre

/-- The actual query formula discharges the reporting interface. Summed
positive frontiers, over every A/lift/occurrence/Q wanted key, cost at most
the original raw mass at each depth. -/
theorem total_storedFrontier_length_le_rawMass {h J k : ℕ} (P d : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (hk : k ≤ J) :
    (∑ w : Wanted h J α, (storedFrontier P d A B C a b c w k).length) ≤
      rawMass h J P d (A ×ˢ (B ×ˢ C)) a b c := by
  simpa only [storedFrontier_eq P d A B C a b c _ hk] using
    RawReporting.total_frontier_length_le_rawMass P d (A ×ˢ (B ×ˢ C)) a b c hk

theorem true_original_stored_reported {h J : ℕ} {P d : ℤ}
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (hh : 0 < h) (hP : 0 < P)
    (t : Original α β γ) (ht : t ∈ A ×ˢ (B ×ˢ C)) (he : difference a b c t = 0) :
    ∃ r ∈ rawOn h J P d (A ×ˢ (B ×ˢ C)) a b c, r.1 = t ∧
      word r ∈ storedFrontier P d A B C a b c (wantedOf r) J := by
  obtain ⟨r, hr, hrt, hp⟩ := RawReporting.true_original_reported
    (A ×ˢ (B ×ˢ C)) a b c hh hP t ht he
  exact ⟨r, hr, hrt, (storedFrontier_eq P d A B C a b c (wantedOf r) le_rfl).symm ▸ hp⟩

end Indices

end ThreeSum.StoredReporting
end

section
/-! unit: Submission.ThreeSum.SubsetTransport (from Submission/Submission/ThreeSum/SubsetTransport.lean) -/

/-! # Transporting compact subset transforms across an explicit equivalence -/

namespace ThreeSum.SubsetTransport

open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def reindex (e : α ≃ β) (f : Finset α → ℤ) (S : Finset β) : ℤ :=
  f (S.map e.symm.toEmbedding)

@[simp] theorem reindex_map (e : α ≃ β) (f : Finset α → ℤ) (S : Finset α) :
    reindex e f (S.map e.toEmbedding) = f S := by
  unfold reindex
  congr 1
  ext a
  simp

theorem sum_powerset_map (e : α ≃ β) (S : Finset α) (f : Finset β → ℤ) :
    (∑ T ∈ (S.map e.toEmbedding).powerset, f T) =
      ∑ T ∈ S.powerset, f (T.map e.toEmbedding) := by
  simp only [Finset.map_eq_image]
  rw [Finset.powerset_image,Finset.sum_image]
  intro A hA B hB he
  exact (Finset.image_inj e.injective).mp he

theorem zeta_map (e : α ≃ β) (f : Finset α → ℤ) (S : Finset α) :
    Subset.zeta (reindex e f) (S.map e.toEmbedding) = Subset.zeta f S := by
  unfold Subset.zeta
  rw [sum_powerset_map]
  simp only [reindex_map]

theorem mobius_map (e : α ≃ β) (f : Finset α → ℤ) (S : Finset α) :
    Subset.mobius (reindex e f) (S.map e.toEmbedding) = Subset.mobius f S := by
  unfold Subset.mobius
  rw [sum_powerset_map]
  simp only [Finset.card_map,reindex_map]

theorem partialZeta_map (e : α ≃ β) (f : Finset α → ℤ) (processed S : Finset α) :
    Subset.partialZeta (processed.map e.toEmbedding) (reindex e f) (S.map e.toEmbedding) =
      Subset.partialZeta processed f S := by
  unfold Subset.partialZeta
  rw [← Finset.map_inter,sum_powerset_map]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.map_sdiff,← Finset.map_union,reindex_map]

theorem mobius_partial_product_map (e : α ≃ β) (f g : Finset α → ℤ)
    (processed preL preR Q : Finset α) :
    Subset.mobius (fun S =>
      Subset.partialZeta (processed.map e.toEmbedding) (reindex e f) (preL.map e.toEmbedding ∪ S) *
      Subset.partialZeta (processed.map e.toEmbedding) (reindex e g) (preR.map e.toEmbedding ∪ S))
      (Q.map e.toEmbedding) =
      Subset.mobius (fun S => Subset.partialZeta processed f (preL ∪ S) *
        Subset.partialZeta processed g (preR ∪ S)) Q := by
  unfold Subset.mobius
  rw [sum_powerset_map]
  simp only [← Finset.map_union,partialZeta_map,Finset.card_map]

end ThreeSum.SubsetTransport
end

section
/-! unit: Submission.ThreeSum.SubsetStages (from Submission/Submission/ThreeSum/SubsetStages.lean) -/

/-!
# Canonical suffix stages of a compact zeta table

Stage `j` has processed exactly the last `j` coordinates. Advancing one
stage is one ordinary zeta pass. Every value and every predecessor used
by these stages remains inside the same cardinality downset.
-/

namespace ThreeSum.SubsetStages

open Finset

/-- The last `j` coordinates of the width-`L` universe. -/
def suffix (L j : ℕ) : Finset (Fin L) := univ.filter fun a => L-j ≤ a.val

@[simp] theorem mem_suffix {L j : ℕ} (a : Fin L) : a ∈ suffix L j ↔ L-j ≤ a.val := by
  simp [suffix]

@[simp] theorem suffix_zero (L : ℕ) : suffix L 0 = ∅ := by
  ext a
  simp only [mem_suffix,Nat.sub_zero,not_le,Finset.notMem_empty,iff_false]
  exact a.isLt

@[simp] theorem suffix_all (L : ℕ) : suffix L L = univ := by
  ext a
  simp [mem_suffix]

def nextCoord {L : ℕ} (j : ℕ) (hj : j < L) : Fin L := ⟨L-1-j,by omega⟩

theorem nextCoord_not_mem {L j : ℕ} (hj : j < L) : nextCoord j hj ∉ suffix L j := by
  simp only [mem_suffix,nextCoord]
  omega

theorem suffix_succ {L j : ℕ} (hj : j < L) :
    suffix L (j+1) = insert (nextCoord j hj) (suffix L j) := by
  ext a
  simp only [mem_suffix,Finset.mem_insert,Fin.ext_iff,nextCoord]
  omega

def stageValue {L : ℕ} (f : Finset (Fin L) → ℤ) (j : ℕ) : Finset (Fin L) → ℤ :=
  Subset.partialZeta (suffix L j) f

@[simp] theorem stageValue_zero {L : ℕ} (f : Finset (Fin L) → ℤ) : stageValue f 0 = f := by
  funext S
  simp [stageValue,Subset.partialZeta_empty]

theorem stageValue_succ {L j : ℕ} (f : Finset (Fin L) → ℤ) (hj : j < L) :
    stageValue f (j+1) = Subset.zetaStep (nextCoord j hj) (stageValue f j) := by
  funext S
  rw [stageValue,suffix_succ hj]
  exact Subset.partialZeta_insert f S (suffix L j) (nextCoord j hj) (nextCoord_not_mem hj)

@[simp] theorem stageValue_all {L : ℕ} (f : Finset (Fin L) → ℤ) :
    stageValue f L = Subset.zeta f := by
  funext S
  have he : S \ univ = (∅ : Finset (Fin L)) := by
    ext a
    simp
  simp [stageValue,Subset.partialZeta,Subset.zeta,he]

/-- The absolute bound is derived from the original input values; no bound
on any intermediate transform is supplied as an extra assumption. -/
theorem stageValue_abs_le {L cut U : ℕ} (f : Finset (Fin L) → ℤ)
    (hf : ∀ S, S.card ≤ cut → |f S| ≤ U) :
    ∀ j ≤ L, ∀ S, S.card ≤ cut → |stageValue f j S| ≤ ((2^j*U : ℕ) : ℤ) := by
  intro j
  induction j with
  | zero =>
    intro hj S hS
    simpa only [stageValue_zero,pow_zero,one_mul] using hf S hS
  | succ j ih =>
    intro hj S hS
    have hjL : j < L := by omega
    have h₁ := ih (by omega) S hS
    have h₂ := ih (by omega) (S.erase (nextCoord j hjL))
      (Subset.zetaStep_stays_in_downset S (nextCoord j hjL) cut hS)
    have hdouble : ((2^(j+1)*U : ℕ) : ℤ) =
        ((2^j*U : ℕ) : ℤ)+((2^j*U : ℕ) : ℤ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [stageValue_succ f hjL,Subset.zetaStep,hdouble]
    split
    · exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    · exact h₁.trans (by have hnonneg : (0 : ℤ) ≤ ((2^j*U : ℕ) : ℤ) := Int.natCast_nonneg _; omega)

/-- A forced prefix can be read directly from its stored suffix stage. -/
theorem stageValue_forced_prefix {L : ℕ} (f : Finset (Fin L) → ℤ)
    (j : ℕ) (pre tail : Finset (Fin L))
    (hp : Disjoint pre (suffix L j)) (ht : tail ⊆ suffix L j) :
    stageValue f j (pre ∪ tail) = ∑ x ∈ tail.powerset, f (pre ∪ x) :=
  Subset.partialZeta_forced_prefix f (suffix L j) pre tail hp ht

end ThreeSum.SubsetStages
end

section
/-! unit: Submission.ThreeSum.BlockIndexedQuery (from Submission/Submission/ThreeSum/BlockIndexedQuery.lean) -/

/-!
# Exact bridge from row-major machine masks to the block reporting query

The explicit coordinate equivalence sends the remaining blocks to a
contiguous suffix. Transport of finite subset sums identifies the machine's
Möbius value with the concrete forced-prefix count used by reporting.
-/

namespace ThreeSum.BlockIndexedQuery

open Finset BlockRows BlockIndex BlockForced BlockEncoding GlobalEncoding
open LocalCoverBounds RawIncidences RawReporting RawPrefixCounts
open scoped BigOperators

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

@[simp] theorem prefixIndices_card {J k : ℕ} (hk : k ≤ J) :
    (prefixIndices J k).card = k := by
  simpa only [prefixIndices,Nat.min_eq_right hk] using (Fin.card_filter_val_lt (n := J) (m := k))

def suffixStage (J L k : ℕ) : ℕ := (J-k)*L

theorem suffixStage_le (J L k : ℕ) : suffixStage J L k ≤ J*L :=
  Nat.mul_le_mul_right L (Nat.sub_le _ _)

theorem index_suffixDomain {J L k : ℕ} (hk : k ≤ J) :
    indexSet (suffixDomain (L := L) (prefixIndices J k)) =
      SubsetStages.suffix (J*L) (suffixStage J L k) := by
  ext x
  obtain ⟨⟨i,a⟩,rfl⟩ := (coordEquiv J L).surjective x
  have hsub : J*L-(J-k)*L = k*L := by
    rw [← Nat.sub_mul,Nat.sub_sub_self hk]
  simp only [mem_indexSet,suffixDomain,mem_join,Finset.mem_compl,mem_prefixIndices,
    Finset.mem_univ,and_true,not_lt,SubsetStages.mem_suffix,suffixStage,coordEquiv_val,hsub]
  constructor
  · intro h
    exact (Nat.mul_le_mul_right L h).trans (Nat.le_add_right _ _)
  · intro h
    by_contra hn
    have hi : i.val+1 ≤ k := by omega
    have hm := Nat.mul_le_mul_right L hi
    simp only [Nat.succ_mul] at hm
    have ha := a.isLt
    omega

def leftPrefix {J L : ℕ} (k : ℕ) (u : Fin J → Finset (Fin L)) : Finset (Fin (J*L)) :=
  indexSet (prefixLeft (prefixIndices J k) u)

def rightPrefix {J L : ℕ} (k : ℕ) (Q u : Fin J → Finset (Fin L)) : Finset (Fin (J*L)) :=
  indexSet (prefixRight (prefixIndices J k) Q u)

def querySet {J L : ℕ} (k : ℕ) (Q : Fin J → Finset (Fin L)) : Finset (Fin (J*L)) :=
  indexSet (remaining (prefixIndices J k) Q)

theorem leftPrefix_disjoint_query {J L : ℕ} (k : ℕ) (Q u : Fin J → Finset (Fin L)) :
    Disjoint (leftPrefix k u) (querySet k Q) := by
  exact (Finset.disjoint_map _).mpr (join_disjoint_compl (prefixIndices J k) u Q)

theorem rightPrefix_disjoint_query {J L : ℕ} (k : ℕ) (Q u : Fin J → Finset (Fin L)) :
    Disjoint (rightPrefix k Q u) (querySet k Q) := by
  exact (Finset.disjoint_map _).mpr
    (join_disjoint_compl (prefixIndices J k) (fun i => Q i \ u i) Q)

theorem querySet_subset_suffix {J L k : ℕ} (hk : k ≤ J) (Q : Fin J → Finset (Fin L)) :
    querySet k Q ⊆ SubsetStages.suffix (J*L) (suffixStage J L k) := by
  rw [← index_suffixDomain hk]
  exact (indexSet_subset _ _).mpr (join_subset _ (fun _ _ => Finset.subset_univ _))

theorem leftPrefix_card {J L h k : ℕ} (hk : k ≤ J) (u : Fin J → Finset (Fin L))
    (hu : ∀ i ∈ prefixIndices J k, (u i).card = h) : (leftPrefix k u).card = k*h := by
  rw [leftPrefix,indexSet_card,prefixLeft,join_card_of_balance _ _ hu,prefixIndices_card hk]

theorem rightPrefix_card {J L h k : ℕ} (hk : k ≤ J) (Q u : Fin J → Finset (Fin L))
    (hQ : ∀ i, (Q i).card = 2*h)
    (hu : ∀ i ∈ prefixIndices J k, u i ⊆ Q i ∧ (u i).card = h) :
    (rightPrefix k Q u).card = k*h := by
  have hc : ∀ i ∈ prefixIndices J k, (Q i \ u i).card = h := by
    intro i hi
    rw [Finset.card_sdiff_of_subset (hu i hi).1,hQ i,(hu i hi).2]
    omega
  rw [rightPrefix,indexSet_card,prefixRight,join_card_of_balance _ _ hc,prefixIndices_card hk]

theorem querySet_card {J L h k : ℕ} (hk : k ≤ J) (Q : Fin J → Finset (Fin L))
    (hQ : ∀ i, (Q i).card = 2*h) : (querySet k Q).card = (J-k)*(2*h) := by
  rw [querySet,indexSet_card,remaining,join_card_of_balance _ _ (fun i _ => hQ i),
    Finset.card_compl,Fintype.card_fin,prefixIndices_card hk]

private theorem sizes_le {J h k : ℕ} (hk : k ≤ J) : k*h+(J-k)*(2*h) ≤ 2*h*J := by
  calc
    _ ≤ k*(2*h)+(J-k)*(2*h) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _
    _ = (k+(J-k))*(2*h) := (Nat.add_mul _ _ _).symm
    _ = _ := by rw [Nat.add_sub_of_le hk]; ring

theorem left_union_card_le {J L h k : ℕ} (hk : k ≤ J) (Q u : Fin J → Finset (Fin L))
    (hQ : ∀ i, (Q i).card = 2*h)
    (hu : ∀ i ∈ prefixIndices J k, (u i).card = h) :
    (leftPrefix k u ∪ querySet k Q).card ≤ 2*h*J := by
  rw [Finset.card_union_of_disjoint (leftPrefix_disjoint_query k Q u),
    leftPrefix_card hk u hu,querySet_card hk Q hQ]
  exact sizes_le hk

theorem right_union_card_le {J L h k : ℕ} (hk : k ≤ J) (Q u : Fin J → Finset (Fin L))
    (hQ : ∀ i, (Q i).card = 2*h)
    (hu : ∀ i ∈ prefixIndices J k, u i ⊆ Q i ∧ (u i).card = h) :
    (rightPrefix k Q u ∪ querySet k Q).card ≤ 2*h*J := by
  rw [Finset.card_union_of_disjoint (rightPrefix_disjoint_query k Q u),
    rightPrefix_card hk Q u hQ hu,querySet_card hk Q hQ]
  exact sizes_le hk

section Histograms

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

def leftSource {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) :
    Finset (Fin (J*(512*h))) → ℤ :=
  SubsetTransport.reindex (coordEquiv J (512*h))
    (fun S => (leftWeights (outputOccurrences q) P B b S : ℤ))

def rightSource {h J : ℕ} (P d : ℤ) (C : Finset γ) (c : γ → ℤ) (q : GlobalOutput h J) :
    Finset (Fin (J*(512*h))) → ℤ :=
  SubsetTransport.reindex (coordEquiv J (512*h))
    (fun S => (rightWeights (outputOccurrences q) P d C c S : ℤ))

theorem leftWeights_le_card {h J : ℕ} (o : Occurrences h J) (P : ℤ)
    (B : Finset β) (b : β → ℤ) (S : Finset (Coord J (512*h))) :
    leftWeights o P B b S ≤ B.card := by
  unfold leftWeights
  split_ifs with ha
  · calc
      _ ≤ ∑ _j ∈ B, (1 : ℕ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = _ := by simp
  · omega

theorem rightWeights_le_card {h J : ℕ} (o : Occurrences h J) (P d : ℤ)
    (C : Finset γ) (c : γ → ℤ) (S : Finset (Coord J (512*h))) :
    rightWeights o P d C c S ≤ C.card := by
  unfold rightWeights
  split_ifs with ha
  · calc
      _ ≤ ∑ _j ∈ C, (1 : ℕ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = _ := by simp
  · omega

theorem leftSource_abs_le {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ)
    (q : GlobalOutput h J) (S : Finset (Fin (J*(512*h)))) : |leftSource P B b q S| ≤ B.card := by
  unfold leftSource SubsetTransport.reindex
  rw [Int.abs_natCast]
  exact_mod_cast leftWeights_le_card (outputOccurrences q) P B b _

theorem rightSource_abs_le {h J : ℕ} (P d : ℤ) (C : Finset γ) (c : γ → ℤ)
    (q : GlobalOutput h J) (S : Finset (Fin (J*(512*h)))) : |rightSource P d C c q S| ≤ C.card := by
  unfold rightSource SubsetTransport.reindex
  rw [Int.abs_natCast]
  exact_mod_cast rightWeights_le_card (outputOccurrences q) P d C c _

def queryValue {h J : ℕ} (P d : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J) (k : ℕ)
    (u : Fin J → Finset (Fin (512*h))) : ℤ :=
  Subset.mobius (fun S =>
    SubsetStages.stageValue (leftSource P B b q) (suffixStage J (512*h) k) (leftPrefix k u ∪ S) *
    SubsetStages.stageValue (rightSource P d C c q) (suffixStage J (512*h) k)
      (rightPrefix k (outputRows q) u ∪ S)) (querySet k (outputRows q))

theorem queryValue_eq_transformPrefixValue {h J k : ℕ} (P d : ℤ)
    (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J)
    (u : Fin J → Finset (Fin (512*h))) (hk : k ≤ J) :
    queryValue P d B C b c q k u =
      transformPrefixValue P d B C b c q (prefixIndices J k) u := by
  unfold queryValue SubsetStages.stageValue
  rw [← index_suffixDomain hk]
  exact SubsetTransport.mobius_partial_product_map (coordEquiv J (512*h)) _ _ _ _ _ _

theorem queryValue_eq_bucket_sum {h J k : ℕ} (P d : ℤ)
    (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J)
    (u : Fin J → Finset (Fin (512*h))) (hk : k ≤ J)
    (hu : ∀ i ∈ prefixIndices J k, u i ⊆ outputRows q i ∧ (u i).card = h) :
    queryValue P d B C b c q k u =
      (∑ t ∈ completedTuples q (prefixIndices J k) u,
        leftBucket P B b t * rightBucket P d C c t : ℕ) := by
  rw [queryValue_eq_transformPrefixValue P d B C b c q u hk]
  exact transformPrefixValue_eq_bucket_sum P d B C b c q _ u hu

end Histograms

end ThreeSum.BlockIndexedQuery
end

section
/-! unit: Submission.ThreeSum.MaskDifference (from Submission/Submission/ThreeSum/MaskDifference.lean) -/

/-! # Exact arithmetic subtraction of one subset mask from another -/

namespace ThreeSum.MaskDifference

open Finset ThreeSum.SubsetAddress

theorem subsetMask_sum {L : ℕ} (S : Finset (Fin L)) :
    subsetMask S = ∑ i ∈ S, 2^i.val := by
  simp [subsetMask,maskOf,natPositions]

@[simp] theorem subsetMask_empty (L : ℕ) : subsetMask (∅ : Finset (Fin L)) = 0 := by
  simp [subsetMask_sum]

theorem subsetMask_eq_zero_iff {L : ℕ} (S : Finset (Fin L)) :
    subsetMask S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    exact subsetMask_injective L (h.trans (subsetMask_empty L).symm)
  · rintro rfl
    exact subsetMask_empty L

theorem subsetMask_union_sdiff {L : ℕ} (Q U : Finset (Fin L)) (hU : U ⊆ Q) :
    subsetMask U+subsetMask (Q \ U) = subsetMask Q := by
  have hd : Disjoint U (Q \ U) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  have he : U ∪ (Q \ U) = Q := by
    ext a
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (ha | ⟨ha,_⟩)
      · exact hU ha
      · exact ha
    · intro ha
      by_cases hb : a ∈ U
      · exact Or.inl hb
      · exact Or.inr ⟨ha,hb⟩
  calc
    _ = (∑ i ∈ U, 2^i.val)+(∑ i ∈ Q \ U, 2^i.val) := by simp only [subsetMask_sum]
    _ = ∑ i ∈ U ∪ (Q \ U), 2^i.val := (Finset.sum_union hd).symm
    _ = subsetMask Q := by rw [he,subsetMask_sum]

theorem subsetMask_sdiff {L : ℕ} (Q U : Finset (Fin L)) (hU : U ⊆ Q) :
    subsetMask Q-subsetMask U = subsetMask (Q \ U) := by
  have h := subsetMask_union_sdiff Q U hU
  omega

theorem subsetMask_sdiff_int {L : ℕ} (Q U : Finset (Fin L)) (hU : U ⊆ Q) :
    (subsetMask Q : ℤ)-(subsetMask U : ℤ) = (subsetMask (Q \ U) : ℤ) := by
  have h := subsetMask_union_sdiff Q U hU
  have hz : (subsetMask U : ℤ)+(subsetMask (Q \ U) : ℤ) = (subsetMask Q : ℤ) := by
    exact_mod_cast h
  omega

end ThreeSum.MaskDifference
end

section
/-! unit: Submission.ThreeSum.BlockMaskLayout (from Submission/Submission/ThreeSum/BlockMaskLayout.lean) -/

/-! # Exact row-major mask packing and prefix scan invariants -/

namespace ThreeSum.BlockMaskLayout

open Finset BlockRows BlockIndex ThreeSum.SubsetAddress
open scoped BigOperators

def rowMask {J L : ℕ} (rows : Fin J → Finset (Fin L)) (i : Fin J) : ℕ :=
  2^(i.val*L)*subsetMask (rows i)

def prefixMask {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) : ℕ :=
  subsetMask (indexSet (join (prefixIndices J k) rows))

theorem mask_join {J L : ℕ} (I : Finset (Fin J)) (rows : Fin J → Finset (Fin L)) :
    subsetMask (indexSet (join I rows)) = ∑ i ∈ I, rowMask rows i := by
  rw [MaskDifference.subsetMask_sum]
  unfold indexSet
  rw [Finset.sum_map]
  unfold join
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Equiv.toEmbedding_apply,coordEquiv_val,pow_add,rowMask,
    MaskDifference.subsetMask_sum,Finset.mul_sum]

theorem prefixMask_eq_sum {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) :
    prefixMask rows k = ∑ i ∈ prefixIndices J k, rowMask rows i := mask_join _ _

@[simp] theorem prefixMask_zero {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    prefixMask rows 0 = 0 := by
  rw [prefixMask_eq_sum]
  simp [prefixIndices]

theorem prefixIndices_succ {J k : ℕ} (hk : k < J) :
    prefixIndices J (k+1) = insert ⟨k,hk⟩ (prefixIndices J k) := by
  ext i
  simp only [mem_prefixIndices,Finset.mem_insert,Fin.ext_iff]
  omega

theorem prefixMask_succ {J L k : ℕ} (rows : Fin J → Finset (Fin L)) (hk : k < J) :
    prefixMask rows (k+1) = prefixMask rows k+rowMask rows ⟨k,hk⟩ := by
  rw [prefixMask_eq_sum,prefixIndices_succ hk,Finset.sum_insert (by simp),prefixMask_eq_sum]
  exact Nat.add_comm _ _

@[simp] theorem prefixMask_all {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    prefixMask rows J = subsetMask (indexSet (flat rows)) := by
  have he : prefixIndices J J = univ := by
    ext i
    simp only [mem_prefixIndices,Finset.mem_univ,iff_true]
    exact i.isLt
  simp only [prefixMask,he,flat]

theorem prefixMask_lt {J L : ℕ} (rows : Fin J → Finset (Fin L)) (k : ℕ) :
    prefixMask rows k < 2^(J*L) := (subsetMask_isMask _).1

theorem rowMask_lt {J L : ℕ} (rows : Fin J → Finset (Fin L)) (i : Fin J) :
    rowMask rows i < 2^(J*L) := by
  have he : prefixMask rows (i.val+1) = prefixMask rows i.val+rowMask rows i :=
    prefixMask_succ rows i.isLt
  have hb := prefixMask_lt rows (i.val+1)
  omega

def rawMasks {J L : ℕ} (rows : Fin J → Finset (Fin L)) : List ℕ :=
  List.ofFn (fun i => subsetMask (rows i))

def packedMasks {J L : ℕ} (rows : Fin J → Finset (Fin L)) : List ℕ := List.ofFn (rowMask rows)

@[simp] theorem rawMasks_length {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    (rawMasks rows).length = J := by simp [rawMasks]

@[simp] theorem packedMasks_length {J L : ℕ} (rows : Fin J → Finset (Fin L)) :
    (packedMasks rows).length = J := by simp [packedMasks]

theorem packedMasks_take_succ {J L j : ℕ} (rows : Fin J → Finset (Fin L)) (hj : j < J) :
    (packedMasks rows).take (j+1) = (packedMasks rows).take j ++ [rowMask rows ⟨j,hj⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj)]
  simp [packedMasks]

end ThreeSum.BlockMaskLayout
end

section
/-! unit: Submission.ThreeSum.LightSourceResidues (from Submission/Submission/ThreeSum/LightSourceResidues.lean) -/

/-!
# Original-input residue keys with a carry offset

The source histogram uses `(x % p + shift) % m`, with two independently
chosen moduli. This procedure computes both remainders from each original
signed input and retains every incidence, including duplicate values.
-/

namespace ThreeSum.LightSourceResidues

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def key (p m : ℕ) (shift x : ℤ) : ℕ := ((x % (p : ℤ) + shift) % (m : ℤ)).toNat

theorem key_cast {p m : ℕ} (hm : 0 < m) (shift x : ℤ) :
    (key p m shift x : ℤ) = (x % (p : ℤ) + shift) % (m : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

theorem key_lt {p m : ℕ} (hm : 0 < m) (shift x : ℤ) : key p m shift x < m := by
  have h := Int.emod_lt_of_pos (x % (p : ℤ) + shift)
    (by exact_mod_cast hm : (0 : ℤ) < m)
  rw [← key_cast hm] at h
  exact_mod_cast h

/-- Arguments: source, destination, count, first modulus, second modulus,
scratch, and signed carry offset. The two remainder calls share scratch. -/
def body (pEmod : ℕ) : Stmt :=
  .for 7 (v 2) (
    (Stmt.seq (
    .call pEmod [M ((Expr.op Op.add (v 0 ) ( v 7))),v 3,v 5] 8 ) (Stmt.seq (
    .call pEmod [(Expr.op Op.add (v 8 ) ( v 6)),v 4,v 5] 9 ) (
    .store ((Expr.op Op.add (v 1 ) ( v 7))) (v 9)))))

def time (n p U D : ℕ) : ℕ :=
  n * (LightResidues.residueBudget U + LightResidues.residueBudget (p+D) + 100) + 6

def word (p m U D : ℕ) : ℕ := 4*U+8*p+4*D+4*m+32

def space (work p U D : ℕ) : ℕ :=
  work + max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2)

def Inv (μ : ℕ → ℤ) (src dst n p m work : ℕ) (shift : ℤ) (i : ℕ)
    (σ : State) : Prop :=
  ∃ (r0 r1 : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [src,dst,n,p,m,work,shift,i,r0,r1],ν⟩ ∧
    (∀ j < i, ν (dst+j) = (key p m shift (μ (src+j)) : ℤ)) ∧
    KeptBut μ ν work dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ends {pEmod : ℕ} (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {src dst n p m work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+n ≤ work) (hdst : dst+n ≤ work)
    (hspace : space work p U D ≤ lim.space) (hsep : Apart src n dst n)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Ends lim P d (body pEmod) ⟨frame [src,dst,n,p,m,work,shift],μ⟩
      (time n p U D) (fun σ =>
        (∀ i < n, σ.mem (dst+i) = (key p m shift (μ (src+i)) : ℤ)) ∧
        KeptBut μ σ.mem work dst n) := by
  have hspace0 : work+(Nat.log 2 (U+1)+2) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_left _ _) work).trans hspace
  have hspace1 : work+(Nat.log 2 (p+D+1)+2) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_right _ _) work).trans hspace
  have hword0 : (4*U+4*p+16 : ℤ) ≤ lim.word := by
    have hb : 4*U+4*p+16 ≤ word p m U D := by unfold word; omega
    exact (by exact_mod_cast hb : (4*U+4*p+16 : ℤ) ≤ (word p m U D : ℤ)).trans hword
  have hword1 : (4*(p+D)+4*m+16 : ℤ) ≤ lim.word := by
    have hb : 4*(p+D)+4*m+16 ≤ word p m U D := by unfold word; omega
    exact (by exact_mod_cast hb : (4*(p+D)+4*m+16 : ℤ) ≤ (word p m U D : ℤ)).trans hword
  have hpre0 : Emod.Pre lim p U work := ⟨hp,hw,hword0,hspace0⟩
  have hpre1 : Emod.Pre lim m (p+D) work := ⟨hm,hw,hword1,hspace1⟩
  have hshift' := abs_le.mp hshift
  unfold body time
  refine Ends.for (Inv μ src dst n p m work shift) n
    (LightResidues.residueBudget U + LightResidues.residueBudget (p+D) + 92)
    ?start ?round ?done ?bound
  case start =>
    refine ⟨0,0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 2).symm)
    · intro j hj
      omega
  case round =>
    rintro i _ hi _ ⟨r0,r1,ν,rfl,written,kept⟩
    have hread : ν (src+i) = μ (src+i) := kept _ ⟨by omega,by omega⟩
    have hx := hvalues i hi
    have hx' := abs_le.mp hx
    have hmod0 : 0 ≤ μ (src+i) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have hmodp : μ (src+i) % (p : ℤ) < (p : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    have hsum : |μ (src+i) % (p : ℤ) + shift| ≤ ((p+D : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      exact abs_le.mpr ⟨by omega,by omega⟩
    have hsum' := abs_le.mp hsum
    have htime0 := LightResidues.emodTime_le (p := p) hx
    have htime1 := LightResidues.emodTime_le (p := m) hsum
    unfold emodTime LightResidues.residueBudget at htime0 htime1
    have hlog0 : Nat.log 2 (1+U) = Nat.log 2 (U+1) := by rw [Nat.add_comm]
    have hlog1 : Nat.log 2 (1+(p+D)) = Nat.log 2 (p+D+1) := by rw [Nat.add_comm]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (x := μ (src+i)) hem hpre0 hx) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (x := μ (src+i)) hem hpre0 hx) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread, LightResidues.residueBudget] <;> omega)
      on_goal -1 => (rintro q0 ν₁ ⟨hresult0,hkeep0⟩; try with_unfolding_none refine Ends.skip ?_))
    subst q0
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (x := μ (src+i) % (p : ℤ) + shift) hem hpre1 hsum) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (x := μ (src+i) % (p : ℤ) + shift) hem hpre1 hsum) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightResidues.residueBudget] <;> omega)
      on_goal -1 => (rintro q1 ν₂ ⟨hresult1,hkeep1⟩; try with_unfolding_none refine Ends.skip ?_))
    rw [← key_cast hm] at hresult1
    subst q1
    have hlt := key_lt (p := p) hm shift (μ (src+i))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (key p m shift (μ (src+i)) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightResidues.residueBudget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,μ (src+i) % (p : ℤ),(key p m shift (μ (src+i)) : ℤ),
      Function.update ν₂ (dst+i) (key p m shift (μ (src+i)) : ℕ),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]
        exact (hkeep1 _ (by omega)).trans ((hkeep0 _ (by omega)).trans (written j hj))
      · simp
    · intro a ⟨ha,hout⟩
      rw [Function.update_of_ne (by omega)]
      exact (hkeep1 a ha).trans ((hkeep0 a ha).trans (kept a ⟨ha,hout⟩))
  case done =>
    rintro _ _ ⟨r0,r1,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r0,r1,ν,rfl,_,_⟩
    simp

theorem meets {pMain pEmod : ℕ}
    (hmain : P[pMain]? = some (body pEmod)) (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {src dst n p m work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ work) (hdst : dst+n ≤ work)
    (hspace : space work p U D ≤ lim.space) (hsep : Apart src n dst n)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,dst,n,p,m,work,shift] μ (time n p U D) (fun _ ν =>
      (∀ i < n, ν (dst+i) = (key p m shift (μ (src+i)) : ℤ)) ∧
      KeptBut μ ν work dst n) := by
  exact Meets.of_body hmain (ends hem hw hd hp hm hsrc hdst hspace hsep hshift hword hvalues)

def program : Program := [body 1,emodBody]

theorem program_meets
    {μ : ℕ → ℤ} {src dst n p m work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ work) (hdst : dst+n ≤ work)
    (hspace : space work p U D ≤ lim.space) (hsep : Apart src n dst n)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,dst,n,p,m,work,shift] μ (time n p U D) (fun _ ν =>
      (∀ i < n, ν (dst+i) = (key p m shift (μ (src+i)) : ℤ)) ∧
      KeptBut μ ν work dst n) := by
  exact meets rfl rfl hw hd hp hm hsrc hdst hspace hsep hshift hword hvalues

theorem time_bound (n p U D : ℕ) :
    time n p U D ≤
      254*n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+6 := by
  unfold time LightResidues.residueBudget
  nlinarith

end ThreeSum.LightSourceResidues
end

section
/-! unit: Submission.ThreeSum.LightSourceHistogram (from Submission/Submission/ThreeSum/LightSourceHistogram.lean) -/

/-!
# Exact source histogram from original signed inputs

This complete wrapper computes the two-modulus key of every original input,
clears the histogram, and increments it once per input incidence. The carry
offset is supplied as a signed integer. No residue-array or histogram oracle
appears in the input contract.
-/

namespace ThreeSum.LightSourceHistogram

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- Arguments: original source, histogram destination, item count, first
modulus, histogram modulus, key scratch, remainder scratch, carry offset. -/
def body (pKeys pHistogram : ℕ) : Stmt :=
  (Stmt.seq (
  .call pKeys [v 0,v 5,v 2,v 3,v 4,v 6,v 7] 8 ) (
  .call pHistogram [v 5,v 1,v 2,v 4] 8
))

def time (n p m U D : ℕ) : ℕ :=
  LightSourceResidues.time n p U D + LightHistogram.histogramTime n m + 40

structure Procs (P : Program) (pMain : ℕ) where
  pKeys : ℕ
  pEmod : ℕ
  pHistogram : ℕ
  pFill : ℕ
  keys : P[pKeys]? = some (LightSourceResidues.body pEmod)
  emod : P[pEmod]? = some emodBody
  histogram : P[pHistogram]? = some (LightHistogram.histogramBody pFill)
  fill : P[pFill]? = some fillBody
  main : P[pMain]? = some (body pKeys pHistogram)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src hist n p m codes work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+n ≤ codes) (hhist : hist+m ≤ codes) (hcodes : codes+n ≤ work)
    (hspace : LightSourceResidues.space work p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,hist,n,p,m,codes,work,shift] μ (time n p m U D)
      (fun _ ν =>
        (∀ i < n, ν (codes+i) =
          (LightSourceResidues.key p m shift (μ (src+i)) : ℤ)) ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun i => LightSourceResidues.key p m shift (μ (src+i))) r n : ℤ)) ∧
        KeptBut μ ν codes hist m) := by
  have hwork : work ≤ lim.space := by
    unfold LightSourceResidues.space at hspace
    omega
  apply Meets.of_body S.main
  unfold body time
  have hkeys := LightSourceResidues.meets (d := d+1) (μ := μ)
    (src := src) (dst := codes) (n := n) (p := p) (m := m) (work := work)
    (U := U) (D := D) (shift := shift) S.keys S.emod hw hd hp hm
    (by omega) hcodes hspace (Or.inl hsrc) hshift hword hvalues
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hkeys _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hkeys ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨keys,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hhistogram := LightHistogram.histogram_meets (d := d+1) (μ := ν₁)
    (src := codes) (dst := hist) (n := n) (p := m) S.histogram S.fill
    (fun i => LightSourceResidues.key p m shift (μ (src+i))) hw hd
    (by omega) (by omega) (Or.inr hhist) keys
    (fun i _ => LightSourceResidues.key_lt hm shift (μ (src+i)))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hhistogram _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hhistogram ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨counts,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,counts,?_⟩
  · intro i hi
    exact (kept₂ _ (Or.inr (by omega))).trans (keys i hi)
  · intro a ⟨ha,hout⟩
    exact (kept₂ a hout).trans (kept₁ a ⟨by omega,Or.inl ha⟩)

def program : Program :=
  [body 1 3,LightSourceResidues.body 2,emodBody,LightHistogram.histogramBody 4,fillBody]

def programProcs : Procs program 0 := ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {src hist n p m codes work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+n ≤ codes) (hhist : hist+m ≤ codes) (hcodes : codes+n ≤ work)
    (hspace : LightSourceResidues.space work p U D ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,hist,n,p,m,codes,work,shift] μ (time n p m U D)
      (fun _ ν =>
        (∀ i < n, ν (codes+i) =
          (LightSourceResidues.key p m shift (μ (src+i)) : ℤ)) ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun i => LightSourceResidues.key p m shift (μ (src+i))) r n : ℤ)) ∧
        KeptBut μ ν codes hist m) := by
  exact programProcs.meets hw hd hp hm hsrc hhist hcodes hspace hshift hword hvalues

theorem time_bound (n p m U D : ℕ) :
    time n p m U D ≤
      278*n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+13*m+63 := by
  have hr := LightSourceResidues.time_bound n p U D
  unfold time LightHistogram.histogramTime LightHistogram.countTime fillTime
  nlinarith

end ThreeSum.LightSourceHistogram
end

section
/-! unit: Submission.ThreeSum.BlockSourceEncoding (from Submission/Submission/ThreeSum/BlockSourceEncoding.lean) -/

/-!
# Original-input histograms give the exact independently trimmed sources

The histogram keys retain the first modular reduction and the signed carry
offset. Looking up the endpoint's final residue therefore counts precisely
the original divisibility condition in `BlockEncoding`. An explicit finite
enumeration accounts for every original input incidence once.
-/

namespace ThreeSum.BlockSourceEncoding

open Finset BlockEncoding GlobalEncoding LocalCoverBounds LightSourceResidues
open scoped BigOperators

set_option maxHeartbeats 1000000

theorem key_eq_iff {p m : ℕ} (hm : 0 < m) (shift x endpoint : ℤ) :
    key p m shift x = LightResidues.residue m 1 endpoint ↔
      (m : ℤ) ∣ x % (p : ℤ) + shift - endpoint := by
  rw [← Int.natCast_inj, key_cast hm, LightResidues.residue_cast hm, one_mul,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]

theorem count_eq_sum {p m : ℕ} (hm : 0 < m) (shift endpoint : ℤ)
    (values : ℕ → ℤ) (n : ℕ) :
    LightHistogram.count (fun i => key p m shift (values i))
      (LightResidues.residue m 1 endpoint) n =
        ∑ i ∈ range n, if (m : ℤ) ∣ values i % (p : ℤ) + shift - endpoint
          then 1 else 0 := by
  unfold LightHistogram.count
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [key_eq_iff hm]

theorem count_eq_sum_of_equiv {β : Type*} [DecidableEq β]
    {p m n : ℕ} (hm : 0 < m) (shift endpoint : ℤ)
    (B : Finset β) (b : β → ℤ) (values : ℕ → ℤ)
    (e : Fin n ≃ B) (hvalues : ∀ i : Fin n, values i.val = b (e i)) :
    LightHistogram.count (fun i => key p m shift (values i))
      (LightResidues.residue m 1 endpoint) n =
        ∑ i ∈ B, if (m : ℤ) ∣ b i % (p : ℤ) + shift - endpoint then 1 else 0 := by
  rw [count_eq_sum hm,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : B, if (m : ℤ) ∣ b i % (p : ℤ) + shift - endpoint then 1 else 0 := by
      apply Fintype.sum_equiv e
      intro i
      rw [hvalues i]
    _ = _ := Finset.sum_coe_sort B
      (fun i : β => if (m : ℤ) ∣ b i % (p : ℤ) + shift - endpoint then (1 : ℕ) else 0)

def modulus (h J : ℕ) : ℕ := localPrime h ^ J

theorem modulus_pos (h J : ℕ) : 0 < modulus h J := pow_pos (localPrime_pos h) J

@[simp] theorem modulus_cast (h J : ℕ) : (modulus h J : ℤ) = globalModulus h J := by
  simp only [modulus,globalModulus,Nat.cast_pow]

section OriginalSources

variable {β : Type*} [DecidableEq β]

theorem leftWeights_eq_histogram {h J n : ℕ} (o : Occurrences h J) (p : ℕ)
    (B : Finset β) (b : β → ℤ) (S : Finset (BlockRows.Coord J (512*h)))
    (values : ℕ → ℤ) (e : Fin n ≃ B)
    (hvalues : ∀ i : Fin n, values i.val = b (e i)) :
    leftWeights o (p : ℤ) B b S =
      if LeftAllowed o S then
        LightHistogram.count (fun i => key p (modulus h J) 0 (values i))
          (LightResidues.residue (modulus h J) 1 (endpointLeft o S)) n
      else 0 := by
  unfold leftWeights
  rw [count_eq_sum_of_equiv (modulus_pos h J) 0 (endpointLeft o S) B b values e hvalues]
  simp only [modulus_cast,add_zero]

theorem rightWeights_eq_histogram {h J n : ℕ} (o : Occurrences h J) (p : ℕ) (shift : ℤ)
    (C : Finset β) (c : β → ℤ) (S : Finset (BlockRows.Coord J (512*h)))
    (values : ℕ → ℤ) (e : Fin n ≃ C)
    (hvalues : ∀ i : Fin n, values i.val = c (e i)) :
    rightWeights o (p : ℤ) shift C c S =
      if RightAllowed o S then
        LightHistogram.count (fun i => key p (modulus h J) shift (values i))
          (LightResidues.residue (modulus h J) 1 (endpointRight o S)) n
      else 0 := by
  unfold rightWeights
  rw [count_eq_sum_of_equiv (modulus_pos h J) shift (endpointRight o S) C c values e hvalues]
  simp only [modulus_cast]

end OriginalSources

end ThreeSum.BlockSourceEncoding
end

section
/-! unit: Submission.ThreeSum.LightSourceGather (from Submission/Submission/ThreeSum/LightSourceGather.lean) -/

/-!
# Residue-indexed source lookup and independent trimming

Each endpoint is reduced by the global modulus and its original-input
histogram count is gathered. The already constructed independent endpoint
flag selects that count or zero. No search through the original inputs is
performed for individual subset masks.
-/

namespace ThreeSum.LightSourceGather

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def value (m : ℕ) (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ) (i : ℕ) : ℕ :=
  if flag i = 1 then hist (LightResidues.residue m 1 (endpoint i)) else 0

theorem value_le {m B : ℕ} (hm : 0 < m) (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ)
    (hhist : ∀ r < m, hist r ≤ B) (i : ℕ) : value m endpoint flag hist i ≤ B := by
  unfold value
  split
  · exact hhist _ (LightResidues.residue_lt hm 1 _)
  · omega

/-- Arguments: raw endpoints, independent flags, source histogram, output,
number of masks, global modulus, and reusable remainder scratch. -/
def body (pEmod : ℕ) : Stmt :=
  .for 7 (v 4) (
    (Stmt.seq (
    .call pEmod [M ((Expr.op Op.add (v 0 ) ( v 7))),v 5,v 6] 8 ) (
    .ite ((Cond.eq (M ((Expr.op Op.add (v 1 ) ( v 7))) ) ( k 1)))
      (.store ((Expr.op Op.add (v 3 ) ( v 7))) (M ((Expr.op Op.add (v 2 ) ( v 8)))))
      (.store ((Expr.op Op.add (v 3 ) ( v 7))) (k 0)))))

def time (n U : ℕ) : ℕ := n*(LightResidues.residueBudget U+80)+6

def Inv (μ : ℕ → ℤ) (raw flags table dst n m work : ℕ)
    (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ), σ = ⟨frame [raw,flags,table,dst,n,m,work,i,r],ν⟩ ∧
    (∀ j < i, ν (dst+j) = (value m endpoint flag hist j : ℤ)) ∧
    KeptBut μ ν work dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pEmod : ℕ}
    (hmain : P[pMain]? = some (body pEmod)) (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {raw flags table dst n m work U B : ℕ}
    (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hm : 0 < m)
    (hraw : raw+n ≤ dst) (hflags : flags+n ≤ dst) (htable : table+m ≤ dst)
    (hdst : dst+n ≤ work) (hspace : work+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (hword : (4*U+4*m+16 : ℤ) ≤ lim.word) (hcountWord : (B : ℤ) ≤ lim.word)
    (hrawRead : ∀ i < n, μ (raw+i) = endpoint i)
    (hrawBound : ∀ i < n, |endpoint i| ≤ (U : ℤ))
    (hflagRead : ∀ i < n, μ (flags+i) = (flag i : ℤ))
    (hflagBound : ∀ i < n, flag i ≤ 1)
    (hhistRead : ∀ r < m, μ (table+r) = (hist r : ℤ))
    (hhistBound : ∀ r < m, hist r ≤ B) :
    Meets lim P pMain d [raw,flags,table,dst,n,m,work] μ (time n U)
      (fun _ ν => (∀ i < n, ν (dst+i) = (value m endpoint flag hist i : ℤ)) ∧
        KeptBut μ ν work dst n) := by
  have hpre : Emod.Pre lim m U work := ⟨hm,hw,hword,hspace⟩
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ raw flags table dst n m work endpoint flag hist) n
    (LightResidues.residueBudget U+72) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hread : ν (raw+i) = endpoint i :=
      (kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hrawRead i hi)
    have hx := hrawBound i hi
    have hx' := abs_le.mp hx
    have hbudget := LightResidues.emodTime_le (p := m) hx
    unfold emodTime LightResidues.residueBudget at hbudget
    have hlog : Nat.log 2 (1+U) = Nat.log 2 (U+1) := by rw [Nat.add_comm]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (x := endpoint i) hem hpre hx) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (x := endpoint i) hem hpre hx) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread, LightResidues.residueBudget] <;> omega)
      on_goal -1 => (rintro q ν₁ ⟨hresult,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    have hcast := LightResidues.residue_cast hm 1 (endpoint i)
    simp only [one_mul] at hcast
    rw [← hcast] at hresult
    subst q
    have hkeyLt := LightResidues.residue_lt hm 1 (endpoint i)
    have hflag : ν₁ (flags+i) = (flag i : ℤ) :=
      (hkeep _ (by omega)).trans
        ((kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hflagRead i hi))
    have hflagB := hflagBound i hi
    have hhist : ν₁ (table+LightResidues.residue m 1 (endpoint i)) =
        (hist (LightResidues.residue m 1 (endpoint i)) : ℤ) :=
      (hkeep _ (by omega)).trans
        ((kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hhistRead _ hkeyLt))
    have hvalue : (hist (LightResidues.residue m 1 (endpoint i)) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hhistBound _ hkeyLt)).trans hcountWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((flag i : ℤ)=1) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hflag, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hflag, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hflag, LightResidues.residueBudget] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have he : flag i=1 := by exact_mod_cast hy
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (hist (LightResidues.residue m 1 (endpoint i)) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hhist, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hhist, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hhist, LightResidues.residueBudget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(LightResidues.residue m 1 (endpoint i) : ℤ),
        Function.update ν₁ (dst+i) (hist (LightResidues.residue m 1 (endpoint i)) : ℕ),
        by simp [update_frame_setLocal],?_,?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [Function.update_of_ne (by omega)]
          exact (hkeep _ (by omega)).trans (written j hj)
        · simp [value,he]
      · intro a ⟨ha,hout⟩
        rw [Function.update_of_ne (by omega)]
        exact (hkeep a ha).trans (kept a ⟨ha,hout⟩)
    · have he : flag i≠1 := by exact_mod_cast hn
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightResidues.residueBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightResidues.residueBudget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(LightResidues.residue m 1 (endpoint i) : ℤ),
        Function.update ν₁ (dst+i) 0,by simp [update_frame_setLocal],?_,?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [Function.update_of_ne (by omega)]
          exact (hkeep _ (by omega)).trans (written j hj)
        · simp [value,he]
      · intro a ⟨ha,hout⟩
        rw [Function.update_of_ne (by omega)]
        exact (hkeep a ha).trans (kept a ⟨ha,hout⟩)
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    simp

def program : Program := [body 1,emodBody]

theorem program_meets
    {μ : ℕ → ℤ} {raw flags table dst n m work U B : ℕ}
    (endpoint : ℕ → ℤ) (flag hist : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hm : 0 < m)
    (hraw : raw+n ≤ dst) (hflags : flags+n ≤ dst) (htable : table+m ≤ dst)
    (hdst : dst+n ≤ work) (hspace : work+(Nat.log 2 (U+1)+2) ≤ lim.space)
    (hword : (4*U+4*m+16 : ℤ) ≤ lim.word) (hcountWord : (B : ℤ) ≤ lim.word)
    (hrawRead : ∀ i < n, μ (raw+i) = endpoint i)
    (hrawBound : ∀ i < n, |endpoint i| ≤ (U : ℤ))
    (hflagRead : ∀ i < n, μ (flags+i) = (flag i : ℤ))
    (hflagBound : ∀ i < n, flag i ≤ 1)
    (hhistRead : ∀ r < m, μ (table+r) = (hist r : ℤ))
    (hhistBound : ∀ r < m, hist r ≤ B) :
    Meets lim program 0 d [raw,flags,table,dst,n,m,work] μ (time n U)
      (fun _ ν => (∀ i < n, ν (dst+i) = (value m endpoint flag hist i : ℤ)) ∧
        KeptBut μ ν work dst n) := by
  exact meets rfl rfl endpoint flag hist hw hd hm hraw hflags htable hdst hspace
    hword hcountWord hrawRead hrawBound hflagRead hflagBound hhistRead hhistBound

theorem time_bound (n U : ℕ) : time n U ≤ 157*n*(Nat.log 2 (U+1)+1)+6 := by
  unfold time LightResidues.residueBudget
  nlinarith

end ThreeSum.LightSourceGather
end

section
/-! unit: Submission.ThreeSum.LightSourceBuild (from Submission/Submission/ThreeSum/LightSourceBuild.lean) -/

/-!
# Building a trimmed source array from original signed inputs

The host first constructs the two-modulus original-input histogram, then
gathers it at the actual endpoint residues. All original input incidences
are counted once, and every subset-mask entry receives its exact independent
trimmed source multiplicity. Both stages share remainder scratch.
-/

namespace ThreeSum.LightSourceBuild

open Light

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Arguments: original source and count; endpoint and flag arrays and count;
first modulus, global modulus, histogram, output, key scratch, remainder
scratch, and signed carry offset. -/
def body (pHistogram pGather : ℕ) : Stmt :=
  (Stmt.seq (
  .call pHistogram [v 0,v 7,v 1,v 5,v 6,v 9,v 10,v 11] 12 ) (
  .call pGather [v 2,v 3,v 7,v 8,v 4,v 6,v 10] 12
))

def time (N n p m U D E : ℕ) : ℕ :=
  LightSourceHistogram.time N p m U D + LightSourceGather.time n E + 100

def word (p m U D E : ℕ) : ℕ := LightSourceResidues.word p m U D+4*E+4*m+16

def space (work p U D E : ℕ) : ℕ :=
  max (LightSourceResidues.space work p U D) (work+(Nat.log 2 (E+1)+2))

structure Procs (P : Program) (pMain : ℕ) where
  pHistogram : ℕ
  pGather : ℕ
  histogram : LightSourceHistogram.Procs P pHistogram
  gather : P[pGather]? = some (LightSourceGather.body histogram.pEmod)
  main : P[pMain]? = some (body pHistogram pGather)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {src N raw flags n p m hist dst codes work U D E : ℕ} {shift : ℤ}
    (endpoint : ℕ → ℤ) (flag : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+N ≤ hist) (hraw : raw+n ≤ hist) (hflags : flags+n ≤ hist)
    (hhist : hist+m ≤ dst) (hdst : dst+n ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : space work p U D E ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D E : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hrawRead : ∀ i < n, μ (raw+i) = endpoint i)
    (hrawBound : ∀ i < n, |endpoint i| ≤ (E : ℤ))
    (hflagRead : ∀ i < n, μ (flags+i) = (flag i : ℤ))
    (hflagBound : ∀ i < n, flag i ≤ 1) :
    Meets lim P pMain d [src,N,raw,flags,n,p,m,hist,dst,codes,work,shift]
      μ (time N n p m U D E) (fun _ ν =>
        (∀ i < n, ν (dst+i) = (LightSourceGather.value m endpoint flag
          (fun r => LightHistogram.count
            (fun j => LightSourceResidues.key p m shift (μ (src+j))) r N) i : ℤ)) ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun j => LightSourceResidues.key p m shift (μ (src+j))) r N : ℤ)) ∧
        Kept μ ν hist) := by
  have hspaceH : LightSourceResidues.space work p U D ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hspaceG : work+(Nat.log 2 (E+1)+2) ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwordH : (LightSourceResidues.word p m U D : ℤ) ≤ lim.word := by
    have hh : LightSourceResidues.word p m U D ≤ word p m U D E := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwordG : (4*E+4*m+16 : ℤ) ≤ lim.word := by
    have hh : 4*E+4*m+16 ≤ word p m U D E := by unfold word; omega
    exact (by exact_mod_cast hh : (4*E+4*m+16 : ℤ) ≤ (word p m U D E : ℤ)).trans hword
  have hcountWord : (N : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (by omega : N ≤ lim.space)).trans hw
  apply Meets.of_body S.main
  unfold body time
  have hh := S.histogram.meets (d := d+1) (μ := μ) (src := src) (hist := hist)
    (n := N) (p := p) (m := m) (codes := codes) (work := work) (U := U) (D := D)
    (shift := shift) hw (by omega) hp hm (by omega) (by omega) hcodes hspaceH
    hshift hwordH hvalues
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceHistogram.time, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, LightSourceGather.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceHistogram.time, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, LightSourceGather.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceHistogram.time, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, LightSourceGather.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨_,counts,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have rawRead : ∀ i < n, ν₁ (raw+i) = endpoint i := by
    intro i hi
    exact (kept₁ _ ⟨by omega,Or.inl (by omega)⟩).trans (hrawRead i hi)
  have flagRead : ∀ i < n, ν₁ (flags+i) = (flag i : ℤ) := by
    intro i hi
    exact (kept₁ _ ⟨by omega,Or.inl (by omega)⟩).trans (hflagRead i hi)
  have hg := LightSourceGather.meets (d := d+1) (μ := ν₁)
    (raw := raw) (flags := flags) (table := hist) (dst := dst) (n := n) (m := m)
    (work := work) (U := E) (B := N) S.gather S.histogram.emod endpoint flag
    (fun r => LightHistogram.count (fun j => LightSourceResidues.key p m shift (μ (src+j))) r N)
    hw (by omega) hm (by omega) (by omega) hhist (by omega) hspaceG hwordG hcountWord
    rawRead hrawBound flagRead hflagBound counts
    (fun r _ => LightHistogram.count_le _ r N)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hg _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hg ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceHistogram.time, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, LightSourceGather.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceHistogram.time, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, LightSourceGather.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceHistogram.time, LightSourceResidues.time, LightResidues.residueBudget, LightHistogram.histogramTime, LightHistogram.countTime, LightSourceGather.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨out,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨out,?_,?_⟩
  · intro r hr
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (counts r hr)
  · intro a ha
    exact (kept₂ a ⟨by omega,Or.inl (by omega)⟩).trans
      (kept₁ a ⟨by omega,Or.inl ha⟩)

def program : Program :=
  [body 1 6,LightSourceHistogram.body 2 4,LightSourceResidues.body 3,emodBody,
    LightHistogram.histogramBody 5,fillBody,LightSourceGather.body 3]

def programProcs : Procs program 0 :=
  ⟨1,6,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {src N raw flags n p m hist dst codes work U D E : ℕ} {shift : ℤ}
    (endpoint : ℕ → ℤ) (flag : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+N ≤ hist) (hraw : raw+n ≤ hist) (hflags : flags+n ≤ hist)
    (hhist : hist+m ≤ dst) (hdst : dst+n ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : space work p U D E ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D E : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hrawRead : ∀ i < n, μ (raw+i) = endpoint i)
    (hrawBound : ∀ i < n, |endpoint i| ≤ (E : ℤ))
    (hflagRead : ∀ i < n, μ (flags+i) = (flag i : ℤ))
    (hflagBound : ∀ i < n, flag i ≤ 1) :
    Meets lim program 0 d [src,N,raw,flags,n,p,m,hist,dst,codes,work,shift]
      μ (time N n p m U D E) (fun _ ν =>
        (∀ i < n, ν (dst+i) = (LightSourceGather.value m endpoint flag
          (fun r => LightHistogram.count
            (fun j => LightSourceResidues.key p m shift (μ (src+j))) r N) i : ℤ)) ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun j => LightSourceResidues.key p m shift (μ (src+j))) r N : ℤ)) ∧
        Kept μ ν hist) := by
  exact programProcs.meets endpoint flag hw hd hp hm hsrc hraw hflags hhist hdst hcodes
    hspace hshift hword hvalues hrawRead hrawBound hflagRead hflagBound

theorem time_bound (N n p m U D E : ℕ) :
    time N n p m U D E ≤
      278*N*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+
      157*n*(Nat.log 2 (E+1)+1)+13*m+169 := by
  have hh := LightSourceHistogram.time_bound N p m U D
  have hg := LightSourceGather.time_bound n E
  unfold time
  omega

end ThreeSum.LightSourceBuild
end

section
/-! unit: Submission.ThreeSum.LightSubsetSetup (from Submission/Submission/ThreeSum/LightSubsetSetup.lean) -/

/-!
# A complete subset-rank program, including table construction

This fixed program constructs both lookup tables in scratch and then ranks
one valid mask. Its cost is quadratic in the bit width. The faster cached
rank contract remains available separately, but no supplied table correctness
assumption appears in the fixed-program result below.
-/

namespace ThreeSum.LightSubsetSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: bit width, cardinality, mask, scratch base. -/
def body (pBuild pPowers pRank : ℕ) : Stmt :=
  (Stmt.seq (
  .set 4 ((Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (((Expr.op Op.add (v 0 ) ( k 1))) ) ( ((Expr.op Op.add (v 0 ) ( k 1)))))))) ) (Stmt.seq (
  .call pBuild [v 3,v 0] 5 ) (Stmt.seq (
  .call pPowers [v 4,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 5 ) (
  .call pRank [v 0,v 1,v 2,v 0,v 3,v 4] 0
))))

def time (L : ℕ) : ℕ := buildTime L + powTableTime (L+1) + rankTime L + 60

structure Procs (P : Program) (pMain pBuild pFill pRow pLinear pPowers pRank : ℕ) : Prop where
  main : P[pMain]? = some (body pBuild pPowers pRank)
  build : P[pBuild]? = some (buildBody pFill pRow)
  fill : P[pFill]? = some fillBody
  row : P[pRow]? = some (rowBody pLinear)
  linear : P[pLinear]? = some LightArray.linearBody
  powers : P[pPowers]? = some powTableBody
  rank : P[pRank]? = some (rankBody pRank)

theorem meets {pMain pBuild pFill pRow pLinear pPowers pRank : ℕ}
    (C : Procs P pMain pBuild pFill pRow pLinear pPowers pRank)
    {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+3 ≤ lim.depth) :
    Meets lim P pMain d [L,k,m,work] μ (time L)
      (fun r μ' => r = (layerRank L k m : ℤ) ∧ Table μ' work L ∧
        Powers μ' (work+tableSize L) L ∧ Kept μ μ' work) := by
  have hsize : L+1 ≤ tableSize L := by unfold tableSize; nlinarith
  have hcastSize : ((L : ℤ)+1)*((L : ℤ)+1) = (tableSize L : ℤ) := by
    simp [tableSize, pow_two]
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work+tableSize L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hbuild := build_meets (d := d+1) (μ := μ) (dst := work) (L := L)
    C.build C.fill C.row C.linear hw (by omega) (by omega) hword
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hbuild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hbuild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨htable,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpowers := powTable_meets (d := d+1) (μ := μ₁) (dst := work+tableSize L)
    (L := L+1) (b := 2) C.powers hw hspace (by
      intro j hj
      have hb : (2^j : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hj
      have hbZ : ((2^j : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
      exact hbZ.trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpowers _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpowers ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro _ μ₂ ⟨hpSeg,hkept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have htable₂ : Table μ₂ work L := by
    intro i hi j hj
    have hb := cell_offset_lt hi hj
    rw [hkept₂ _ (by omega)]
    exact htable i hi j hj
  have hpowSpec := powers_of_segment hpSeg
  have hrank := rank_meets C.rank μ₂ hw (by omega) hspace hword htable₂ hpowSpec
    L k m le_rfl hm (d+1) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrank _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrank ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro res μ₃ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  refine ⟨by simpa using hres, htable₂, hpowSpec, ?_⟩
  intro a ha
  exact (hkept₂ a (by omega)).trans (hkept₁ a (by omega))

def program : Program :=
  [body 1 5 6, buildBody 2 3, fillBody, rowBody 4,
    LightArray.linearBody, powTableBody, rankBody 6]

theorem program_procs : Procs program 0 1 2 3 4 5 6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L k m work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hm : IsMask L k m) (hd : d+L+3 ≤ lim.depth) :
    Meets lim program 0 d [L,k,m,work] μ (time L)
      (fun r μ' => r = (layerRank L k m : ℤ) ∧ Table μ' work L ∧
        Powers μ' (work+tableSize L) L ∧ Kept μ μ' work) :=
  meets program_procs hw hspace hword hm hd

theorem time_bound (L : ℕ) : time L ≤ 1200*(L+1)^2 := by
  have hb := buildTime_bound L
  unfold time powTableTime rankTime
  nlinarith

end ThreeSum.LightSubsetSetup
end

section
/-! unit: Submission.ThreeSum.LightSubsetOffset (from Submission/Submission/ThreeSum/LightSubsetOffset.lean) -/

/-! # The layer-offset scan for compact downset addresses -/

namespace ThreeSum.LightSubsetOffset

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program} {d : ℕ}

theorem layerOffset_bound (L k : ℕ) : layerOffset L k ≤ k*2^L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [layerOffset_succ]
    have hb := Nat.choose_le_two_pow L k
    nlinarith

def body : Stmt :=
  (Stmt.seq (
  .set 5 (k 0) ) (Stmt.seq (
  .for 4 (v 2) (
    .set 5 ((Expr.op Op.add (v 5 ) ( M ((Expr.op Op.add (Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 1 ) ( ((Expr.op Op.add (v 3 ) ( k 1))))) )) ( v 4))))))) ) (
  .set 0 (v 5)
)))

def time (k : ℕ) : ℕ := 30*k+20

theorem meets {pOffset table W L k : ℕ}
    (hprog : P[pOffset]? = some body) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : table+tableSize W ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (htable : Table μ table W) (hL : L ≤ W) (hk : k ≤ W) :
    Meets lim P pOffset d [table,L,k,W] μ (time k)
      (fun r μ' => r = (layerOffset L k : ℤ) ∧ μ' = μ) := by
  have hsize : W+1 ≤ tableSize W := by unfold tableSize; nlinarith
  have hpow : (2^L : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hacc (i : ℕ) (hi : i ≤ k) :
      (layerOffset L i : ℤ) ≤ lim.word := by
    have hm := Nat.mul_le_mul (show i ≤ W+1 by omega) hpow
    have hb := (layerOffset_bound L i).trans hm
    have hbZ : (layerOffset L i : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ) := by
      exact_mod_cast hb
    exact hbZ.trans hword
  have hcast : (L : ℤ)*((W : ℤ)+1) = ((L*(W+1) : ℕ) : ℤ) := by push_cast; rfl
  apply Meets.of_body hprog
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 30*k+6)
    (Q := fun σ => σ = ⟨frame [table,L,k,W,k,(layerOffset L k : ℕ)],μ⟩)
    (fun i σ => σ = ⟨frame [table,L,k,W,i,(layerOffset L i : ℕ)],μ⟩)
    k 22 ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [update_frame_setLocal]
  · rintro i _ hi _ rfl
    have hiW : i ≤ W := by omega
    have htRead := htable L hL i hiW
    have haddr : table+L*(W+1)+i < lim.space := by
      have hh := cell_offset_lt hL hiW
      omega
    have haddrEq : ((table : ℤ)+(L : ℤ)*((W : ℤ)+1)+(i : ℤ)).toNat =
        table+L*(W+1)+i := by
      have he : (table : ℤ)+(L : ℤ)*((W : ℤ)+1)+(i : ℤ) =
          ((table+L*(W+1)+i : ℕ) : ℤ) := by push_cast; rfl
      rw [he, Int.toNat_natCast]
    have htReadZ : μ (((table : ℤ)+(L : ℤ)*((W : ℤ)+1)+(i : ℤ)).toNat) =
        (L.choose i : ℤ) := by rw [haddrEq, htRead]
    have hsum := hacc (i+1) (by omega)
    rw [layerOffset_succ, Nat.cast_add] at hsum
    have hnonneg : (0 : ℤ) ≤ (layerOffset L i : ℤ) := Int.natCast_nonneg _
    have hcNonneg : (0 : ℤ) ≤ (L.choose i : ℤ) := Int.natCast_nonneg _
    refine Ends.setLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, htReadZ] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [update_frame_setLocal, htReadZ, layerOffset_succ]
  · intro σ hc hs
    exact hs
  · rintro i _ hi _ rfl
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · intro σ hs
    rw [hs]
    have hf := hacc k le_rfl
    have hn : (0 : ℤ) ≤ (layerOffset L k : ℤ) := Int.natCast_nonneg _
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (layerOffset L k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

end ThreeSum.LightSubsetOffset
end

section
/-! unit: Submission.ThreeSum.LightZetaCell (from Submission/Submission/ThreeSum/LightZetaCell.lean) -/

/-!
# An actual compact-table zeta-cell update

The fixed procedure builds its own Pascal and power tables, ranks the input
mask, deletes the requested coordinate, ranks the smaller mask if necessary,
and writes the zeta addition at the compact downset address. The scratch area
is polynomial in the width. Neither addresses nor table values are supplied
by an oracle.
-/

namespace ThreeSum.LightZetaCell

open Light ThreeSum.SubsetAddress ThreeSum.MaskErase
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Correct contents at all compact addresses within the stored downset. -/
def TableAt {L : ℕ} (μ : ℕ → ℤ) (src cut : ℕ) (f : Finset (Fin L) → ℤ) : Prop :=
  ∀ S, S.card ≤ cut → μ (src+subsetRank S) = f S

def KeptExcept (μ μ' : ℕ → ℤ) (work changed : ℕ) : Prop :=
  ∀ i < work, i ≠ changed → μ' i = μ i

/-- Arguments: width, cardinality, mask, coordinate, source, destination,
and scratch. The destination contains only `downsetCap` data cells. -/
def body (pSetup pOffset pErase pRank : ℕ) : Stmt :=
  (Stmt.seq (
  .set 10 ((Expr.op Op.add (v 6 ) ( (Expr.op Op.mul (((Expr.op Op.add (v 0 ) ( k 1))) ) ( ((Expr.op Op.add (v 0 ) ( k 1)))))))) ) (Stmt.seq (
  .call pSetup [v 0,v 1,v 2,v 6] 7 ) (Stmt.seq (
  .call pOffset [v 6,v 0,v 1,v 0] 8 ) (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 7 ) ( v 8))) ) (Stmt.seq (
  .call pErase [v 0,v 3,v 2,v 0,v 10] 11 ) (
  .ite ((Cond.lt (v 11 ) ( v 2)))
    ((Stmt.seq (.call pRank [v 0,(Expr.op Op.sub (v 1 ) ( k 1)),v 11,v 0,v 6,v 10] 12 ) (Stmt.seq (
      .call pOffset [v 6,v 0,(Expr.op Op.sub (v 1 ) ( k 1)),v 0] 13 ) (Stmt.seq (
      .set 14 ((Expr.op Op.add (v 12 ) ( v 13))) ) (
      .store ((Expr.op Op.add (v 5 ) ( v 9))) ((Expr.op Op.add (M ((Expr.op Op.add (v 4 ) ( v 9))) ) ( M ((Expr.op Op.add (v 4 ) ( v 14)))))))))))
    (.store ((Expr.op Op.add (v 5 ) ( v 9))) (M ((Expr.op Op.add (v 4 ) ( v 9)))))
))))))

def time (L : ℕ) : ℕ := LightSubsetSetup.time L +
  LightMaskErase.time L + rankTime L + 2*LightSubsetOffset.time L + 200

private theorem rank_offset {L : ℕ} (S : Finset (Fin L)) :
    layerRank L S.card (subsetMask S) + layerOffset L S.card = subsetRank S := by
  simp only [subsetRank, downsetRank, (subsetMask_isMask S).2, Nat.add_comm]

theorem meets {pThis pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hThis : P[pThis]? = some (body pSetup pOffset pErase pRank))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut src dst work U d : ℕ}
    (S : Finset (Fin L)) (a : Fin L) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+downsetCap L cut ≤ work) (hdst : dst+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : 2*(U : ℤ) ≤ lim.word)
    (hread : TableAt μ src cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hS : S.card ≤ cut) (hd : d+L+4 ≤ lim.depth) :
    Meets lim P pThis d [L,S.card,subsetMask S,a.val,src,dst,work] μ (time L)
      (fun _ μ' => μ' (dst+subsetRank S) = Subset.zetaStep a f S ∧
        KeptExcept μ μ' work (dst+subsetRank S)) := by
  have hm := subsetMask_isMask S
  have hk := hm.le_width
  have hrS := subsetRank_lt hS
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hfS := abs_le.mp (hvalues S hS)
  have hRankSum : (layerRank L S.card (subsetMask S) : ℤ) +
      (layerOffset L S.card : ℤ) = (subsetRank S : ℤ) := by
    exact_mod_cast rank_offset S
  have hRankNonneg : (0 : ℤ) ≤ layerRank L S.card (subsetMask S) := Int.natCast_nonneg _
  have hOffsetNonneg : (0 : ℤ) ≤ layerOffset L S.card := Int.natCast_nonneg _
  have hcastSize : ((L : ℤ)+1)*((L : ℤ)+1) = (tableSize L : ℤ) := by
    simp [tableSize,pow_two]
  apply Meets.of_body hThis
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (work+tableSize L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcastSize, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcastSize] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcastSize] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hSetup := LightSubsetSetup.meets (d := d+1) (μ := μ) C hw hspace hword₀ hm (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hSetup _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hSetup ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      on_goal -1 => (rintro fullRank μ₁ ⟨hFullRank,hTable,hPowers,hKept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hSread : μ₁ (src+subsetRank S) = f S :=
    (hKept _ (by omega)).trans (hread S hS)
  have hOff := LightSubsetOffset.meets (d := d+1) hOffset μ₁ hw (by omega) hword hTable le_rfl hk
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hOff _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hOff ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      on_goal -1 => (rintro fullOffset μ₂ ⟨hFullOffset,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetRank S : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hFullRank, hFullOffset, hRankSum, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hFullRank, hFullOffset, hRankSum, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hFullRank, hFullOffset, hRankSum, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hDel := LightMaskErase.meets hErase μ₁ hw hspace hword₀ hPowers
    L a.val (subsetMask S) le_rfl (Nat.le_of_lt a.isLt) hm.1 (d+1) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hDel _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hDel ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      on_goal -1 => (rintro erased μ₂ ⟨hErased,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((eraseMask L a.val (subsetMask S) : ℤ) < (subsetMask S : ℤ)) (fun hbitZ => ?_) (fun hnotZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hErased, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hErased, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hErased, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have ha : a ∈ S := (eraseMask_lt_iff S a).mp (by exact_mod_cast hbitZ)
    have hkpos : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
    have hsubCard : (S.card : ℤ)-1 = ((S.card-1 : ℕ) : ℤ) := by omega
    have hE : (S.erase a).card ≤ cut := (Finset.card_le_card (Finset.erase_subset _ _)).trans hS
    have hrE := subsetRank_lt hE
    have hfE := abs_le.mp (hvalues (S.erase a) hE)
    have hEread : μ₁ (src+subsetRank (S.erase a)) = f (S.erase a) :=
      (hKept _ (by omega)).trans (hread _ hE)
    have hMask := eraseMask_isMask S a ha
    have hkE : S.card-1 ≤ L := by omega
    have hRankE : (layerRank L (S.card-1) (eraseMask L a.val (subsetMask S)) : ℤ) +
        (layerOffset L (S.card-1) : ℤ) = (subsetRank (S.erase a) : ℤ) := by
      rw [eraseMask_subsetMask, ← Finset.card_erase_of_mem ha]
      exact_mod_cast rank_offset (S.erase a)
    have hRankENonneg : (0 : ℤ) ≤ layerRank L (S.card-1) (eraseMask L a.val (subsetMask S)) :=
      Int.natCast_nonneg _
    have hOffsetENonneg : (0 : ℤ) ≤ layerOffset L (S.card-1) := Int.natCast_nonneg _
    have hRankCall := rank_meets C.rank μ₁ hw (by omega) hspace hword₀ hTable hPowers
      L (S.card-1) (eraseMask L a.val (subsetMask S)) le_rfl hMask (d+1) (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hRankCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hRankCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hErased, hsubCard, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hErased, hsubCard, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hErased, hsubCard, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      on_goal -1 => (rintro erasedRank μ₂ ⟨hErasedRank,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    have hOffCall := LightSubsetOffset.meets (d := d+1) hOffset μ₁ hw (by omega)
      hword hTable le_rfl hkE
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hOffCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hOffCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsubCard, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsubCard, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsubCard, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      on_goal -1 => (rintro erasedOffset μ₂ ⟨hErasedOffset,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetRank (S.erase a) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hErasedRank, hErasedOffset, hRankE, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hErasedRank, hErasedOffset, hRankE, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hErasedRank, hErasedOffset, hRankE, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+subsetRank S) (f S + f (S.erase a)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hSread, hEread, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hSread, hEread, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hSread, hEread, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    constructor
    · simp only [Function.update_self, Subset.zetaStep, ha, ite_true]
    · intro i hi hne
      change Function.update μ₁ (dst+subsetRank S) (f S + f (S.erase a)) i = μ i
      rw [Function.update_of_ne hne]
      exact hKept i hi
  · have ha : a ∉ S := by
      intro ha
      exact hnotZ (by exact_mod_cast (eraseMask_lt_iff S a).mpr ha)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+subsetRank S) (f S) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hSread, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hSread, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hSread, LightSubsetSetup.time, LightMaskErase.time, rankTime, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    constructor
    · simp only [Function.update_self, Subset.zetaStep, ha, ite_false]
    · intro i hi hne
      change Function.update μ₁ (dst+subsetRank S) (f S) i = μ i
      rw [Function.update_of_ne hne]
      exact hKept i hi

def program : Program :=
  [body 1 8 9 7, LightSubsetSetup.body 2 6 7, buildBody 3 4, fillBody, rowBody 5,
    LightArray.linearBody, powTableBody, rankBody 7, LightSubsetOffset.body, LightMaskErase.body 9]

theorem program_procs : LightSubsetSetup.Procs program 1 2 3 4 5 6 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut src dst work U d : ℕ}
    (S : Finset (Fin L)) (a : Fin L) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+downsetCap L cut ≤ work) (hdst : dst+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : 2*(U : ℤ) ≤ lim.word)
    (hread : TableAt μ src cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hS : S.card ≤ cut) (hd : d+L+4 ≤ lim.depth) :
    Meets lim program 0 d [L,S.card,subsetMask S,a.val,src,dst,work] μ (time L)
      (fun _ μ' => μ' (dst+subsetRank S) = Subset.zetaStep a f S ∧
        KeptExcept μ μ' work (dst+subsetRank S)) :=
  meets rfl program_procs rfl rfl S a f hw hsrc hdst hspace hword hvalueWord hread hvalues hS hd

theorem time_bound (L : ℕ) : time L ≤ 2000*(L+1)^2 := by
  have h := LightSubsetSetup.time_bound L
  unfold time LightMaskErase.time LightSubsetOffset.time rankTime
  nlinarith

end ThreeSum.LightZetaCell
end

section
/-! unit: Submission.ThreeSum.SourceTableLayout (from Submission/Submission/ThreeSum/SourceTableLayout.lean) -/

/-!
# The actual compact enumeration uses the actual compact table addresses

This bridges a sequentially constructed source array to `TableAt`: the mask
stored at `subsetRank S` by the existing enumerator is exactly `subsetMask S`.
No additional scatter, rank oracle, or arbitrary enumeration is required.
-/

namespace ThreeSum.SourceTableLayout

open SubsetAddress

set_option maxHeartbeats 800000

theorem layerRank_zero (L : ℕ) : layerRank L 0 0 = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simpa only [layerRank,if_pos (Nat.two_pow_pos L)] using ih

theorem getD_map_of_lt {α β : Type*} (l : List α) (f : α → β)
    (a : α) (b : β) {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i b = f (l.getD i a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getD_eq_getElem _ _ hi]
  exact List.getElem_map ..

theorem enumerateLayer_getD_rank {L k m : ℕ} (hm : IsMask L k m) (fallback : ℕ) :
    (enumerateLayer L k).getD (layerRank L k m) fallback = m := by
  induction L generalizing k m fallback with
  | zero =>
      have hk := hm.le_width
      have hb := hm.1
      have hk0 : k=0 := by omega
      have hm0 : m=0 := by simp only [pow_zero] at hb; omega
      subst k; subst m
      simp [enumerateLayer,layerRank]
  | succ L ih =>
      cases k with
      | zero =>
          have hm0 := (isMask_zero (L+1) m).mp hm
          subst m
          simp [enumerateLayer,layerRank_zero]
      | succ k =>
          rw [enumerateLayer,if_pos hm.le_width]
          by_cases hc : m < 2^L
          · rw [layerRank,if_pos hc]
            rw [List.getD_append _ _ _ _ (by
              rw [enumerateLayer_length]
              exact layerRank_lt (hm.low hc))]
            exact ih (hm.low hc) fallback
          · have hh := (hm.high (Nat.le_of_not_gt hc)).2
            simp only [Nat.add_sub_cancel] at hh
            rw [layerRank,if_neg hc]
            simp only [Nat.add_sub_cancel]
            rw [List.getD_append_right _ _ _ _ (by
              rw [enumerateLayer_length]
              omega),enumerateLayer_length,Nat.add_sub_cancel_left]
            rw [getD_map_of_lt _ _ 0 _ (by
              rw [enumerateLayer_length]
              exact layerRank_lt hh),ih hh 0]
            omega

theorem enumerateThrough_getD_rank {L k m cut : ℕ} (hm : IsMask L k m)
    (hk : k ≤ cut) (fallback : ℕ) :
    (enumerateThrough L cut).getD (downsetRank L m) fallback = m := by
  induction cut with
  | zero =>
      have hk0 : k=0 := by omega
      subst k
      simpa only [enumerateThrough,downsetRank,hm.2,layerOffset_zero,zero_add] using
        enumerateLayer_getD_rank hm fallback
  | succ cut ih =>
      rw [enumerateThrough]
      by_cases hlow : k ≤ cut
      · rw [List.getD_append _ _ _ _ (by
          rw [enumerateThrough_length]
          have hlt := layerRank_lt hm
          have hle := layerOffset_mono L (Nat.succ_le_succ hlow)
          simp only [Nat.succ_eq_add_one] at hle
          rw [layerOffset_succ L k] at hle
          unfold downsetRank
          rw [hm.2]
          omega)]
        exact ih hlow
      · have he : k=cut+1 := by omega
        subst k
        rw [downsetRank,hm.2]
        rw [List.getD_append_right _ _ _ _ (by
          rw [enumerateThrough_length]
          omega),enumerateThrough_length,Nat.add_sub_cancel_left]
        exact enumerateLayer_getD_rank hm fallback

theorem enumerateDownset_getD_rank {L cut m : ℕ}
    (hm : m < 2^L) (hk : weight L m ≤ cut) (fallback : ℕ) :
    (enumerateDownset L cut).getD (downsetRank L m) fallback = m := by
  exact enumerateThrough_getD_rank ⟨hm,rfl⟩ (le_min hk (weight_le_width hm)) fallback

theorem enumerateDownset_getD_subsetRank {L cut : ℕ} (S : Finset (Fin L))
    (hS : S.card ≤ cut) (fallback : ℕ) :
    (enumerateDownset L cut).getD (subsetRank S) fallback = subsetMask S := by
  have hmask := subsetMask_isMask S
  exact enumerateDownset_getD_rank hmask.1 (hmask.2.trans_le hS) fallback

def maskAt (L cut i : ℕ) : ℕ := (enumerateDownset L cut).getD i 0

def setAt (L cut i : ℕ) : Finset (Fin L) := MaskDecode.decode L (maskAt L cut i)

theorem maskAt_mem {L cut i : ℕ} (hi : i < downsetCap L cut) :
    maskAt L cut i ∈ enumerateDownset L cut := by
  unfold maskAt
  rw [List.getD_eq_getElem _ _ (by simpa only [enumerateDownset_length] using hi)]
  exact List.getElem_mem _

theorem maskAt_lt {L cut i : ℕ} (hi : i < downsetCap L cut) :
    maskAt L cut i < 2^L :=
  ((mem_enumerateDownset L cut _).mp (maskAt_mem hi)).1

theorem setAt_card {L cut i : ℕ} (hi : i < downsetCap L cut) :
    (setAt L cut i).card ≤ cut := by
  rw [setAt,MaskDecode.decode_card (maskAt_lt hi)]
  exact ((mem_enumerateDownset L cut _).mp (maskAt_mem hi)).2

theorem subsetMask_setAt {L cut i : ℕ} (hi : i < downsetCap L cut) :
    subsetMask (setAt L cut i) = maskAt L cut i :=
  MaskDecode.subsetMask_decode (maskAt_lt hi)

theorem setAt_subsetRank {L cut : ℕ} (S : Finset (Fin L)) (hS : S.card ≤ cut) :
    setAt L cut (subsetRank S) = S := by
  rw [setAt,maskAt,enumerateDownset_getD_subsetRank S hS,MaskDecode.decode_subsetMask]

/-- A sequential source-array construction using the actual enumerated masks
already has the address layout consumed by the suffix zeta program. -/
theorem tableAt_of_enumeration {L cut base : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (f : Finset (Fin L) → ℤ)
    (hread : ∀ i < downsetCap L cut,
      μ (base+i) = value ((enumerateDownset L cut).getD i 0))
    (hvalue : ∀ S, S.card ≤ cut → value (subsetMask S) = f S) :
    LightZetaCell.TableAt μ base cut f := by
  intro S hS
  rw [hread _ (subsetRank_lt hS),enumerateDownset_getD_subsetRank S hS]
  exact hvalue S hS

theorem tableAt_of_setAt {L cut base : ℕ} {μ : ℕ → ℤ}
    (f : Finset (Fin L) → ℤ)
    (hread : ∀ i < downsetCap L cut, μ (base+i) = f (setAt L cut i)) :
    LightZetaCell.TableAt μ base cut f := by
  intro S hS
  rw [hread _ (subsetRank_lt hS),setAt_subsetRank S hS]

end ThreeSum.SourceTableLayout
end

section
/-! unit: Submission.ThreeSum.LightZetaBatch (from Submission/Submission/ThreeSum/LightZetaBatch.lean) -/

/-!
# A compact layer pass of zeta updates

The input masks occupy an actual memory segment. Each loop iteration
loads one mask and invokes the verified compact-cell routine. The source
and mask segments are preserved, and all destination entries omitted
from the mask list retain their previous values. There is no scan of
the ambient cube in this procedure.
-/

namespace ThreeSum.LightZetaBatch

open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell
open ThreeSum.MaskDecode

variable {lim : Limits} {P : Program}

/-- Arguments: width, cardinality, number of masks, mask base,
coordinate, source, destination, scratch. -/
def body (pCell : ℕ) : Stmt :=
  .for 8 (v 2)
    (.call pCell [v 0,v 1,M ((Expr.op Op.add (v 3 ) ( v 8))),v 4,v 5,v 6,v 7] 9)

def time (L n : ℕ) : ℕ := n*(LightZetaCell.time L+40)+10

def values {L : ℕ} (μ : ℕ → ℤ) (dst : ℕ) (masks : List ℕ)
    (a : Fin L) (f : Finset (Fin L) → ℤ) (S : Finset (Fin L)) : ℤ :=
  if subsetMask S ∈ masks then Subset.zetaStep a f S else μ (dst+subsetRank S)

def Inv {L : ℕ} (μ : ℕ → ℤ) (cut cardinal maskBase src dst work : ℕ)
    (masks : List ℕ) (a : Fin L) (f : Finset (Fin L) → ℤ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cardinal,masks.length,maskBase,a.val,src,dst,work,j,r],μ'⟩ ∧
    KeptBut μ μ' work dst (downsetCap L cut) ∧
    TableAt μ' dst cut (values μ dst (masks.take j) a f)

theorem meets {pMain pCell pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pCell))
    (hcell : P[pCell]? = some (LightZetaCell.body pSetup pOffset pErase pRank))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut cardinal maskBase src dst work U d : ℕ}
    (masks : List ℕ) (a : Fin L) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+downsetCap L cut ≤ work) (hdst : dst+downsetCap L cut ≤ work)
    (hmasks : maskBase+masks.length ≤ work)
    (hsepSrc : Apart src (downsetCap L cut) dst (downsetCap L cut))
    (hsepMasks : Apart maskBase masks.length dst (downsetCap L cut))
    (hspace : work+LightPascal.tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : 2*(U : ℤ) ≤ lim.word)
    (hread : TableAt μ src cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hseg : SegN μ maskBase masks)
    (hvalid : ∀ m ∈ masks, IsMask L cardinal m) (hcardinal : cardinal ≤ cut)
    (hd : d+L+5 ≤ lim.depth) :
    Meets lim P pMain d [L,cardinal,masks.length,maskBase,a.val,src,dst,work]
      μ (time L masks.length)
      (fun _ μ' => TableAt μ' dst cut (values μ dst masks a f) ∧
        KeptBut μ μ' work dst (downsetCap L cut)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ cut cardinal maskBase src dst work masks a f)
    masks.length (LightZetaCell.time L+25) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,SameOn.refl,?_⟩
    · simp [update_frame_setLocal]
      change frame [(L : ℤ),cardinal,masks.length,maskBase,a.val,src,dst,work,0] =
        frame ([(L : ℤ),cardinal,masks.length,maskBase,a.val,src,dst,work,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro S hS
      simp [values]
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hkept,hout⟩
    let m := masks[j]
    have hm : IsMask L cardinal m := hvalid m (List.getElem_mem hj)
    let S := decode L m
    have hScard : S.card = cardinal := by
      dsimp only [S]
      rw [decode_card hm.1,hm.2]
    have hSmask : subsetMask S = m := subsetMask_decode hm.1
    have hS : S.card ≤ cut := hScard.trans_le hcardinal
    have hrS := subsetRank_lt hS
    have hsource : TableAt μ' src cut f := by
      intro T hT
      have hr := subsetRank_lt hT
      exact (hkept _ ⟨by omega,by omega⟩).trans (hread T hT)
    have hmaskread : μ' (maskBase+j) = (m : ℤ) := by
      exact (hkept _ ⟨by omega,by omega⟩).trans (hseg.getElem hj)
    have hcall := LightZetaCell.meets (d := d+1) hcell C hOffset hErase S a f
      hw hsrc hdst hspace hword hvalueWord hsource hvalues hS (by omega)
    rw [hScard,hSmask] at hcall
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmaskread, LightZetaCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmaskread, LightZetaCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmaskread, LightZetaCell.time] <;> omega)
      on_goal -1 => (rintro res μ'' ⟨hnew,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,res,μ'',?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hkeep i hi.1 (by omega)).trans (hkept i hi)
    · intro T hT
      have hrT := subsetRank_lt hT
      have htake : masks.take (j+1) = masks.take j ++ [m] := by
        simpa only [m] using List.take_succ_eq_append_getElem (l := masks) hj
      by_cases heq : T = S
      · subst T
        rw [hnew]
        simp [values,htake,hSmask]
      · have hrne : dst+subsetRank T ≠ dst+subsetRank S := by
          intro hh
          apply heq
          exact subsetRank_injective L (Nat.add_left_cancel hh)
        have hmne : subsetMask T ≠ m := by
          intro hh
          apply heq
          exact subsetMask_injective L (hh.trans hSmask.symm)
        rw [hkeep _ (by omega) hrne,hout T hT]
        simp only [values,htake,List.mem_append,List.mem_singleton,hmne,or_false]
  case done =>
    rintro _ _ ⟨r,μ',rfl,hkept,hout⟩
    exact ⟨by simpa only [List.take_length] using hout,hkept⟩
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem values_layer {L cardinal : ℕ} (μ : ℕ → ℤ) (dst : ℕ)
    (a : Fin L) (f : Finset (Fin L) → ℤ) (S : Finset (Fin L)) :
    values μ dst (enumerateLayer L cardinal) a f S =
      if S.card = cardinal then Subset.zetaStep a f S else μ (dst+subsetRank S) := by
  have hm := subsetMask_isMask S
  simp only [values,mem_enumerateLayer,IsMask,hm.1,true_and,hm.2]

theorem time_bound (L n : ℕ) : time L n ≤ 2100*(L+1)^2*(n+1) := by
  have h := LightZetaCell.time_bound L
  have hmul := Nat.mul_le_mul_left n h
  have hpoly : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  have hsmall := Nat.mul_le_mul_left n (show 40 ≤ 100*(L+1)^2 by omega)
  unfold time
  nlinarith

end ThreeSum.LightZetaBatch
end

section
/-! unit: Submission.ThreeSum.LightSubsetEnumeration (from Submission/Submission/ThreeSum/LightSubsetEnumeration.lean) -/

/-!
# Output-sensitive subset-layer enumeration in the benchmark language

The recursive routine writes into consecutive output cells. Empty layers
return immediately; a zero-cardinality layer emits one mask. The two
recursive children share the output buffer and write adjacent, disjoint
segments. No ambient Boolean cube is scanned and no output list is copied.
-/

namespace ThreeSum.LightSubsetEnumeration

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def output (L k pref : ℕ) : List ℤ :=
  (enumerateLayer L k).map (fun m => ((pref+m : ℕ) : ℤ))

@[simp] theorem output_length (L k pref : ℕ) :
    (output L k pref).length = L.choose k := by
  simp [output,enumerateLayer_length]

@[simp] theorem output_zero (L pref : ℕ) : output L 0 pref = [pref] := by
  simp [output,enumerateLayer]

theorem output_empty {L k : ℕ} (hk : L < k) (pref : ℕ) : output L k pref = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [output_length,Nat.choose_eq_zero_of_lt hk]

theorem output_succ {L k : ℕ} (hk : k+1 ≤ L+1) (pref : ℕ) :
    output (L+1) (k+1) pref =
      output L (k+1) pref ++ output L k (pref+2^L) := by
  simp [output,enumerateLayer,hk,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

/-- Arguments: remaining width, cardinality, pref, output base, powers base.
The pref contains the already selected high bits. -/
def body (pSelf : ℕ) : Stmt :=
  .ite ((Cond.lt (v 1 ) ( k 1)))
    ((Stmt.seq (.store (v 3) (v 2) ) ( .set 0 (k 1))))
    (.ite ((Cond.lt (v 0 ) ( v 1)))
      (.set 0 (k 0))
      ((Stmt.seq (.set 5 ((Expr.op Op.sub (v 0 ) ( k 1))) ) (Stmt.seq (
        .call pSelf [v 5,v 1,v 2,v 3,v 4] 6 ) (Stmt.seq (
        .call pSelf [v 5,(Expr.op Op.sub (v 1 ) ( k 1)),(Expr.op Op.add (v 2 ) ( M ((Expr.op Op.add (v 4 ) ( v 5))))),(Expr.op Op.add (v 3 ) ( v 6)),v 4] 7 ) (
        .set 0 ((Expr.op Op.add (v 6 ) ( v 7)))))))))

def time (L k : ℕ) : ℕ := 150*enumerationWork L k

theorem work_pos (L k : ℕ) : 1 ≤ enumerationWork L k := by
  cases L with
  | zero => cases k <;> simp [enumerationWork]
  | succ L =>
    cases k with
    | zero => simp [enumerationWork]
    | succ k =>
      simp only [enumerationWork]
      split <;> omega

theorem time_bound (L k : ℕ) :
    time L k ≤ 150*((4*L+1)*L.choose k+1) := by
  exact Nat.mul_le_mul_left 150 (enumerationWork_bound L k)

theorem meets {pEnum W powers : ℕ}
    (hprog : P[pEnum]? = some (body pEnum))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ L k pref dst : ℕ, ∀ μ : ℕ → ℤ,
      L ≤ W → k ≤ W+1 → pref+2^L ≤ 2^W →
      dst+L.choose k ≤ powers → Powers μ powers W →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pEnum d [L,k,pref,dst,powers] μ (time L k)
        (fun r μ' => r = (L.choose k : ℤ) ∧
          Seg μ' dst (output L k pref) ∧ SameOutside μ μ' dst (L.choose k)) := by
  have hpowWord : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have hn : (2^W : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : ((2^W : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ) := by exact_mod_cast hn
    exact hz.trans hword
  intro L
  induction L with
  | zero =>
    intro k pref dst μ hL hk hprefix hdst hpowers d hd
    have htime : 150 ≤ 150*enumerationWork 0 k := Nat.mul_le_mul_left 150 (work_pos 0 k)
    have hprefNat : pref ≤ 2^W := (Nat.le_add_right _ _).trans hprefix
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      have hz : (pref : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hprefNat
      exact hz.trans hpowWord
    cases k with
    | zero =>
      have hdspace : dst+1 ≤ lim.space := by simpa using hdst.trans (by omega)
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (pref : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨rfl,?_,?_⟩
      · simp [output_zero,seg_cons]
      · intro a ha
        simp only [Nat.choose_zero_right] at ha
        change Function.update μ dst (pref : ℤ) a = _
        exact Function.update_of_ne (by omega) _ _
    | succ k =>
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp, ?_, SameOutside.refl⟩
      rw [output_empty (L := 0) (k := k+1) (by omega) pref]
      exact Seg.nil
  | succ L ih =>
    intro k pref dst μ hL hk hprefix hdst hpowers d hd
    have htime : 150 ≤ 150*enumerationWork (L+1) k :=
      Nat.mul_le_mul_left 150 (work_pos (L+1) k)
    have hLW : L ≤ W := by omega
    have hprefNat : pref ≤ 2^W := (Nat.le_add_right _ _).trans hprefix
    have hprefZ : (pref : ℤ) ≤ lim.word := by
      have hz : (pref : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hprefNat
      exact hz.trans hpowWord
    cases k with
    | zero =>
      have hdspace : dst+1 ≤ lim.space := by simpa using hdst.trans (by omega)
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (pref : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,?_,?_⟩
      · simp [output_zero,seg_cons]
      · intro a ha
        simp only [Nat.choose_zero_right] at ha
        change Function.update μ dst (pref : ℤ) a = _
        exact Function.update_of_ne (by omega) _ _
    | succ k =>
      apply Meets.of_body hprog
      unfold body time
      refine Ends.iteLast (fun h => False.elim (by simp at h <;> omega)) (fun _ => ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (((L+1 : ℕ) : ℤ) < ((k+1 : ℕ) : ℤ)) (fun hemptyZ => ?_) (fun hfullZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hempty : L+1 < k+1 := by exact_mod_cast hemptyZ
        have hnot : ¬ k+1 ≤ L+1 := by omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, hnot, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork, hnot] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork, hnot] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp [Nat.choose_eq_zero_of_lt hempty], ?_, SameOutside.refl⟩
        rw [output_empty hempty pref]
        exact Seg.nil
      · have hfull : k+1 ≤ L+1 := by exact_mod_cast (le_of_not_gt hfullZ)
        have hchoose : (L+1).choose (k+1) = L.choose (k+1)+L.choose k := by
          rw [Nat.choose_succ_succ,Nat.add_comm]
        have hdst₀ : dst+L.choose (k+1) ≤ powers := by omega
        have hdst₁ : dst+L.choose (k+1)+L.choose k ≤ powers := by omega
        have hprefix₀ : pref+2^L ≤ 2^W := by
          have he : 2^(L+1)=2^L+2^L := by rw [pow_succ]; omega
          omega
        have hprefix₁ : pref+2^L+2^L ≤ 2^W := by
          have he : 2^(L+1)=2^L+2^L := by rw [pow_succ]; omega
          omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumerationWork, hfull, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumerationWork, hfull] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumerationWork, hfull] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        have hchild₀ := ih (k+1) pref dst μ hLW hk hprefix₀ hdst₀ hpowers (d+1) (by omega)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild₀ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild₀ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, enumerationWork, hfull, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, enumerationWork, hfull] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, enumerationWork, hfull] <;> omega)
      on_goal -1 => (rintro n₀ μ₁ ⟨hn₀,hseg₀,hsame₀⟩; try with_unfolding_none refine Ends.skip ?_))
        have hpowers₁ : Powers μ₁ powers W := by
          intro i hi
          rw [hsame₀ (powers+i) (Or.inr (by omega))]
          exact hpowers i hi
        have hpowerRead := hpowers₁ L hLW
        have hargPrefix : (pref : ℤ)+μ₁ (powers+L) = ((pref+2^L : ℕ) : ℤ) := by
          rw [hpowerRead]
          push_cast
          rfl
        have hprefixArgBound : (pref : ℤ)+μ₁ (powers+L) ≤ lim.word := by
          rw [hargPrefix]
          have hb : pref+2^L ≤ 2^W := by omega
          have hz : ((pref+2^L : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hb
          exact hz.trans hpowWord
        have hreadNonneg : (0 : ℤ) ≤ μ₁ (powers+L) := by
          rw [hpowerRead]
          exact Int.natCast_nonneg _
        have hpowerEqInt : (2 : ℤ)^L = μ₁ (powers+L) := by
          simpa using hpowerRead.symm
        have hpowerIntNonneg : (0 : ℤ) ≤ (2 : ℤ)^L := by positivity
        have hprefixIntBound : (pref : ℤ)+(2 : ℤ)^L ≤ lim.word := by
          rw [hpowerEqInt]
          exact hprefixArgBound
        have hchild₁ := ih k (pref+2^L) (dst+L.choose (k+1)) μ₁
          hLW (by omega) hprefix₁ hdst₁ hpowers₁ (d+1) (by omega)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild₁ _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild₁ ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, enumerationWork, hfull, hn₀, hargPrefix, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, enumerationWork, hfull, hn₀, hargPrefix] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, enumerationWork, hfull, hn₀, hargPrefix] <;> omega)
      on_goal -1 => (rintro n₁ μ₂ ⟨hn₁,hseg₁,hsame₁⟩; try with_unfolding_none refine Ends.skip ?_))
        have htotalBound : ((L.choose (k+1)+L.choose k : ℕ) : ℤ) ≤ lim.word := by
          have hn : L.choose (k+1)+L.choose k ≤ lim.space := by omega
          have hz : ((L.choose (k+1)+L.choose k : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
            exact_mod_cast hn
          exact hz.trans hw
        have hseg₀' : Seg μ₂ dst (output L (k+1) pref) :=
          hseg₀.of_sameOutside hsame₁ (Or.inl (by simp))
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L.choose (k+1)+L.choose k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, enumerationWork, hfull, hn₀, hn₁, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, enumerationWork, hfull, hn₀, hn₁] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, enumerationWork, hfull, hn₀, hn₁] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simpa [hchoose],?_,?_⟩
        · rw [output_succ hfull,seg_append,output_length]
          exact ⟨hseg₀',hseg₁⟩
        · exact hsame₀.then hsame₁ (fun a ha => by
            rw [hchoose] at ha
            constructor <;> omega)

def program : Program := [body 0]

theorem program_meets {W powers L k pref dst d : ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hL : L ≤ W) (hk : k ≤ W+1) (hprefix : pref+2^L ≤ 2^W)
    (hdst : dst+L.choose k ≤ powers) (hpowers : Powers μ powers W)
    (hd : d+L ≤ lim.depth) :
    Meets lim program 0 d [L,k,pref,dst,powers] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        Seg μ' dst (output L k pref) ∧ SameOutside μ μ' dst (L.choose k)) :=
  meets rfl hw hspace hword L k pref dst μ hL hk hprefix hdst hpowers d hd

end ThreeSum.LightSubsetEnumeration
end


