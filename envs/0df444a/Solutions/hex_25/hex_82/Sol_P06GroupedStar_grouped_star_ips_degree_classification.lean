-- Prove2me | solution 1 for P06GroupedStar.grouped_star_ips_degree_classification
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T12:39:48.008166+00:00
-- url     : https://prove2.me/submissions/4fe69890-388e-4954-abb2-275dc6fa9030

import Definitions.hex_c9.hex_95.Def_T69P06GroupedStar
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Multiset

-- Source module: GroupedSupport
namespace P06GroupedStar
noncomputable section

/-- The position cyclically following a block end. -/
def blockNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨if i.val + 1 < m then i.val + 1 else 0, by split_ifs <;> omega⟩

/-- The cyclic predecessor of a block start. -/
def blockPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m - 1 else i.val - 1, by split_ifs <;> omega⟩

theorem blockPrev_next {m : ℕ} (hm : 0 < m) (i : Fin m) :
    blockPrev hm (blockNext hm i) = i := by
  apply Fin.ext
  have hi : i.val < m := i.isLt
  by_cases h : i.val + 1 < m
  · simp [blockPrev, blockNext, h]
  · have hlast : i.val = m - 1 := by omega
    have hlastnot : ¬ m - 1 + 1 < m := by omega
    simp [blockPrev, blockNext, h, hlast, hlastnot]

theorem blockNext_prev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    blockNext hm (blockPrev hm i) = i := by
  apply Fin.ext
  simp only [blockPrev, blockNext]
  have hi : i.val < m := i.isLt
  split_ifs <;> omega

theorem blockNext_bijective {m : ℕ} (hm : 0 < m) :
    Function.Bijective (blockNext hm) := by
  constructor
  · intro i j h
    have h' := congrArg (blockPrev hm) h
    simpa only [blockPrev_next] using h'
  · intro i
    exact ⟨blockPrev hm i, blockNext_prev hm i⟩

/-- Each block end maps to the following start, with the final end wrapping to
position zero; this handles arbitrary nonuniform contiguous block lengths. -/
theorem blockEnds_card_eq_starts {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    (blockEnds m blockStart).card = (blockStarts m blockStart).card := by
  apply Finset.card_bijective (blockNext hm) (blockNext_bijective hm)
  intro i
  simp only [blockEnds, blockStarts, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold blockNext
  split_ifs with h
  · simp [h]
  · simp [h, hfirst]

/-- Every valid partition has at least one block and at most m blocks. -/
theorem blockCount_pos_le {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    0 < blockCount m blockStart ∧ blockCount m blockStart ≤ m := by
  constructor
  · apply Finset.card_pos.mpr
    exact ⟨⟨0, hm⟩, by simp [blockStarts, hfirst]⟩
  · exact (Finset.card_le_univ (blockStarts m blockStart)).trans (by simp)

end
end P06GroupedStar

-- Source module: GroupedRank
namespace P06GroupedStar
noncomputable section

/-- The block starts at or before a position. -/
def startsThrough {m : ℕ} (blockStart : Fin m → Bool) (i : Fin m) : Finset (Fin m) :=
  (blockStarts m blockStart).filter fun j => j.val ≤ i.val

theorem startsThrough_nonempty {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) (i : Fin m) :
    (startsThrough blockStart i).Nonempty := by
  refine ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩
  · exact Nat.zero_le _

theorem startsThrough_subset {m : ℕ} (blockStart : Fin m → Bool) (i : Fin m) :
    startsThrough blockStart i ⊆ blockStarts m blockStart := Finset.filter_subset _ _

/-- Zero-based block index, valid because the first position starts a block. -/
def positionBlock {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) (i : Fin m) :
    Fin (blockCount m blockStart) :=
  ⟨(startsThrough blockStart i).card - 1, by
    have hp : 0 < (startsThrough blockStart i).card :=
      Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst i)
    have hle := Finset.card_le_card (startsThrough_subset blockStart i)
    dsimp [blockCount]
    omega⟩

/-- Between two positions with no new start, their block ranks agree. -/
theorem startsThrough_same_without_start {m : ℕ} (blockStart : Fin m → Bool)
    (i : Fin m) (hi : 0 < i.val) (hnot : blockStart i = false) :
    startsThrough blockStart i = startsThrough blockStart ⟨i.val - 1, by omega⟩ := by
  ext j
  simp only [startsThrough, blockStarts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hle⟩
    have hne : j.val ≠ i.val := by
      intro heq
      have heq' : j = i := Fin.ext heq
      subst j
      simp [hnot] at hj
    exact ⟨hj, by omega⟩
  · rintro ⟨hj, hle⟩
    exact ⟨hj, by omega⟩

theorem positionBlock_same_without_start {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (i : Fin m) (hi : 0 < i.val) (hnot : blockStart i = false) :
    positionBlock blockStart hm hfirst i =
      positionBlock blockStart hm hfirst ⟨i.val - 1, by omega⟩ := by
  apply Fin.ext
  change (startsThrough blockStart i).card - 1 =
    (startsThrough blockStart ⟨i.val - 1, by omega⟩).card - 1
  rw [startsThrough_same_without_start blockStart i hi hnot]

/-- A later start strictly increases the count of starts seen so far. -/
theorem startsThrough_card_strict {m : ℕ} (blockStart : Fin m → Bool)
    (i j : Fin m) (hj : blockStart j = true) (hlt : i.val < j.val) :
    (startsThrough blockStart i).card < (startsThrough blockStart j).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [startsThrough, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  · intro heq
    have hjmem : j ∈ startsThrough blockStart j := by
      simp [startsThrough, blockStarts, hj]
    have hjnot : j ∉ startsThrough blockStart i := by
      intro hmem
      have hle : j.val ≤ i.val := (Finset.mem_filter.mp hmem).2
      omega
    rw [← heq] at hjmem
    exact hjnot hjmem

/-- Distinct block starts have distinct zero-based block indices. -/
theorem positionBlock_injOn_starts {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    Set.InjOn (positionBlock blockStart hm hfirst) (blockStarts m blockStart) := by
  intro i hi j hj heq
  have hi' : blockStart i = true := (Finset.mem_filter.mp hi).2
  have hj' : blockStart j = true := (Finset.mem_filter.mp hj).2
  by_contra hne
  have hval : i.val ≠ j.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hposi : 0 < (startsThrough blockStart i).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst i)
  have hposj : 0 < (startsThrough blockStart j).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst j)
  have hrank := congrArg Fin.val heq
  change (startsThrough blockStart i).card - 1 =
    (startsThrough blockStart j).card - 1 at hrank
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hc := startsThrough_card_strict blockStart i j hj' hlt
    omega
  · have hc := startsThrough_card_strict blockStart j i hi' hgt
    omega

/-- Every block index is represented by its unique block start. -/
theorem positionBlock_surjective_on_starts {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (b : Fin (blockCount m blockStart)) :
    ∃ i : Fin m, blockStart i = true ∧ positionBlock blockStart hm hfirst i = b := by
  have hcard :
      ((blockStarts m blockStart).image (positionBlock blockStart hm hfirst)).card =
        Fintype.card (Fin (blockCount m blockStart)) := by
    rw [Finset.card_image_of_injOn (positionBlock_injOn_starts blockStart hm hfirst)]
    exact (Fintype.card_fin _).symm
  have himage := Finset.eq_univ_of_card _ hcard
  have hb : b ∈ (blockStarts m blockStart).image (positionBlock blockStart hm hfirst) := by
    rw [himage]
    exact Finset.mem_univ _
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hb
  exact ⟨i, (Finset.mem_filter.mp hi).2, heq⟩

/-- Between distinct block ends, a new block start is encountered. -/
theorem startsThrough_card_strict_of_ends {m : ℕ} (blockStart : Fin m → Bool)
    (i j : Fin m) (hi : i ∈ blockEnds m blockStart) (hlt : i.val < j.val) :
    (startsThrough blockStart i).card < (startsThrough blockStart j).card := by
  have hnext : i.val + 1 < m := by have hj := j.isLt; omega
  let next : Fin m := ⟨i.val + 1, hnext⟩
  have hstart : blockStart next = true := by
    have he := (Finset.mem_filter.mp hi).2
    simpa [blockEnds, next, hnext] using he
  have hltNext : i.val < next.val := by simp [next]
  have hstrict := startsThrough_card_strict blockStart i next hstart hltNext
  have hsub : startsThrough blockStart next ⊆ startsThrough blockStart j := by
    intro x hx
    simp only [startsThrough, Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hn : next.val ≤ j.val := by simp [next]; omega
    omega
  exact lt_of_lt_of_le hstrict (Finset.card_le_card hsub)

/-- Different block ends also have distinct block indices. -/
theorem positionBlock_injOn_ends {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    Set.InjOn (positionBlock blockStart hm hfirst) (blockEnds m blockStart) := by
  intro i hi j hj heq
  by_contra hne
  have hval : i.val ≠ j.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hposi : 0 < (startsThrough blockStart i).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst i)
  have hposj : 0 < (startsThrough blockStart j).card :=
    Finset.card_pos.mpr (startsThrough_nonempty blockStart hm hfirst j)
  have hrank := congrArg Fin.val heq
  change (startsThrough blockStart i).card - 1 =
    (startsThrough blockStart j).card - 1 at hrank
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hc := startsThrough_card_strict_of_ends blockStart i j hi hlt
    omega
  · have hc := startsThrough_card_strict_of_ends blockStart j i hj hgt
    omega

/-- Every block index is also represented by a block end. -/
theorem positionBlock_surjective_on_ends {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (b : Fin (blockCount m blockStart)) :
    ∃ i : Fin m, i ∈ blockEnds m blockStart ∧
      positionBlock blockStart hm hfirst i = b := by
  have hcard :
      ((blockEnds m blockStart).image (positionBlock blockStart hm hfirst)).card =
        Fintype.card (Fin (blockCount m blockStart)) := by
    rw [Finset.card_image_of_injOn (positionBlock_injOn_ends blockStart hm hfirst)]
    rw [blockEnds_card_eq_starts blockStart hm hfirst]
    exact (Fintype.card_fin _).symm
  have himage := Finset.eq_univ_of_card _ hcard
  have hb : b ∈ (blockEnds m blockStart).image (positionBlock blockStart hm hfirst) := by
    rw [himage]
    exact Finset.mem_univ _
  exact Finset.mem_image.mp hb

end
end P06GroupedStar

-- Source module: GroupedCubeParity
namespace P06GroupedStar

open MvPolynomial

/-- A monomial of total degree below the number of coordinates omits one. -/
theorem groupedCube_monomial_missing {k : ℕ} (P : Poly k)
    (e : Fin k →₀ ℕ) (he : e ∈ P.support) (hd : P.totalDegree < k) :
    ∃ i : Fin k, e i = 0 := by
  classical
  by_contra h
  push_neg at h
  have hsum : k ≤ ∑ i : Fin k, e i := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, e i := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.one_le_iff_ne_zero.mpr (h i)
  have htotal : e.sum (fun _ a => a) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree he
  have heq : (∑ i : Fin k, e i) = e.sum (fun _ a => a) := by
    symm
    exact Finsupp.sum_fintype e (fun _ a => a) (by intro _; rfl)
  omega

/-- Summing a monomial over a Boolean cube cancels in an unused coordinate. -/
theorem groupedCube_monomial_sum_zero {k : ℕ} (i : Fin k)
    (e : Fin k →₀ ℕ) (c : F2) (hi : e i = 0) :
    (∑ y : Fin k → F2,
      MvPolynomial.eval₂ (RingHom.id F2) y (MvPolynomial.monomial e c)) = 0 := by
  classical
  let flip (y : Fin k → F2) := Function.update y i (y i + 1)
  have hinvol (y : Fin k → F2) : flip (flip y) = y := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [flip]
      calc
        (y i + 1) + 1 = y i + (1 + 1) := by ac_rfl
        _ = y i := by rw [ZModModule.add_self 1]; simp
    · simp [flip, hji]
  have hne (y : Fin k → F2) : flip y ≠ y := by
    intro h
    have hv := congrArg (fun f : Fin k → F2 => f i) h
    have hone : (1 : F2) = 0 := by
      have hv' : y i + 1 = y i + 0 := by simpa [flip] using hv
      exact add_left_cancel hv'
    exact one_ne_zero hone
  have hmon (y : Fin k → F2) :
      MvPolynomial.eval₂ (RingHom.id F2) (flip y) (MvPolynomial.monomial e c) =
      MvPolynomial.eval₂ (RingHom.id F2) y (MvPolynomial.monomial e c) := by
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro v hv
    by_cases hvi : v = i
    · subst v
      have hne' := Finsupp.mem_support_iff.mp hv
      rw [hi] at hne'
      exact (hne' rfl).elim
    · simp [flip, hvi]
  apply Finset.sum_ninvolution (g := flip)
  · intro y
    rw [hmon]
    exact ZModModule.add_self _
  · intro y _ hnot
    exact hne y hnot
  · intro y
    exact Finset.mem_univ _
  · intro y
    exact hinvol y

/-- A polynomial of degree below the dimension has zero Boolean-cube sum. -/
theorem cube_sum_zero_of_totalDegree_lt {k : ℕ} (P : Poly k)
    (hdeg : P.totalDegree < k) :
    (∑ y : Fin k → F2, MvPolynomial.eval₂ (RingHom.id F2) y P) = 0 := by
  classical
  rw [MvPolynomial.as_sum P]
  simp only [MvPolynomial.eval₂_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨i, hi⟩ := groupedCube_monomial_missing P e he hdeg
  exact groupedCube_monomial_sum_zero i e (MvPolynomial.coeff e P) hi

/-- The indicator of all cube points except the all-one point has sum one. -/
theorem cube_sum_except_one (k : ℕ) (hk : 1 ≤ k) :
    (∑ y : Fin k → F2, if ∀ i, y i = 1 then (0 : F2) else 1) = 1 := by
  classical
  have hone (y : Fin k → F2) : (∀ i, y i = 1) ↔ y = 1 := by
    constructor
    · intro hy
      funext i
      exact hy i
    · intro hy i
      rw [hy]
      simp
  have hcardNat :
      (Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card =
        ∑ y : Fin k → F2, if y ≠ 1 then 1 else 0 := by
    simpa using (Finset.card_filter (fun y : Fin k → F2 => y ≠ 1) Finset.univ)
  have hcard :
      (∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0) =
        ((Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card : F2) := by
    rw [hcardNat, Nat.cast_sum]
    simp
  have hcount :
      (Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card = 2 ^ k - 1 := by
    rw [Finset.filter_ne' Finset.univ 1]
    simp [Fintype.card_fun, F2]
  have hcast : ((2 ^ k - 1 : ℕ) : F2) = 1 := by
    have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.natCast_self]
    simp [show k ≠ 0 by omega, ZModModule.neg_eq_self]
  have hsum :
      (∑ y : Fin k → F2, if ∀ i, y i = 1 then (0 : F2) else 1) =
        ∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = 1
    · simp [hy]
    · have hnot : ¬∀ i, y i = 1 := fun hall => hy ((hone y).mp hall)
      simp [hy, hnot]
  calc
    _ = ∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0 := hsum
    _ = ((Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card : F2) := hcard
    _ = ((2 ^ k - 1 : ℕ) : F2) := by rw [hcount]
    _ = 1 := hcast

end P06GroupedStar

-- Source module: GroupedGenericAlgebra
namespace P06GroupedStar
noncomputable section

/-- The two falsifying rows of a first-prefix gate add to its multilinear defect. -/
theorem firstPrefixIndicatorSum {n : ℕ} (y p : Poly n) :
    (1 + y) * (1 + p) + y * p = 1 + y + p := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- The four falsifying rows of a continuing-prefix gate add to its defect. -/
theorem laterPrefixIndicatorSum {n : ℕ} (a y p : Poly n) :
    (1 + a) * (1 + y) * p + (1 + a) * y * p +
      a * (1 + y) * (1 + p) + a * y * p = p + a * (1 + y) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  have h4 : (4 : Poly n) = 0 := by
    calc
      (4 : Poly n) = 2 + 2 := by norm_num
      _ = 0 := by rw [h2]; simp
  ring_nf
  rw [h2, h4]
  simp

/-- The first branch and its truth-table defect derive the first block prefix. -/
theorem firstPrefixStep {n : ℕ} (x y p : Poly n) :
    x * (1 + p) = x * y + x * (1 + y + p) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- A branch and a local prefix defect extend the derivation to the next position. -/
theorem laterPrefixStep {n : ℕ} (x a y p : Poly n) :
    x * (1 + p) =
      x * (1 + a) + a * (x * y) + x * (p + a * (1 + y)) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- Every listed truth-table clause is an original IPS generator. -/
theorem prefixClause_mem_generators (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (p : Poly (2*m+1)) (hp : p ∈ prefixBad m blockStart i) :
    p ∈ originalGenerators m blockStart := by
  have hflat : p ∈ Finset.univ.toList.flatMap (prefixBad m blockStart) :=
    List.mem_flatMap.mpr ⟨i, by simp, hp⟩
  simp only [originalGenerators, List.mem_append]
  tauto

/-- An original generator has an actual placeholder in the joint polynomial. -/
theorem generator_has_placeholder (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    ∃ j : Fin (originalGenerators m blockStart).length,
      (originalGenerators m blockStart).getD j.val 0 = p := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
  refine ⟨⟨i, hi⟩, ?_⟩
  simpa [List.getD, List.getElem?_eq_getElem hi] using heq

/-- Pick an actual source placeholder for a listed generator. -/
def generatorPlaceholder (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    JointPoly m blockStart :=
  MvPolynomial.X (Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp)))

theorem generatorPlaceholder_zero (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (generatorPlaceholder m blockStart p hp) = 0 := by
  exact MvPolynomial.aeval_X (R := F2) (zeroPlaceholders m blockStart)
    (Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp)))

theorem generatorPlaceholder_actual (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    MvPolynomial.aeval (substituteGenerators m blockStart)
      (generatorPlaceholder m blockStart p hp) = p := by
  calc
    _ = (originalGenerators m blockStart).getD
        (Classical.choose (generator_has_placeholder m blockStart p hp)).val 0 :=
      MvPolynomial.aeval_X (R := F2) (substituteGenerators m blockStart)
        (Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp)))
    _ = p := Classical.choose_spec (generator_has_placeholder m blockStart p hp)

theorem generatorPlaceholder_degree (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    (generatorPlaceholder m blockStart p hp).totalDegree ≤ 1 := by
  unfold generatorPlaceholder
  exact (MvPolynomial.totalDegree_X _).le

/-- The two false rows for a start prefix really occur in the original system. -/
theorem firstPrefixClauses_present (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : i.val = 0 ∨ blockStart i = true) :
    (1 + X (yVar m i)) * (1 + X (pVar m i)) ∈ prefixBad m blockStart i ∧
      X (yVar m i) * X (pVar m i) ∈ prefixBad m blockStart i := by
  constructor
  · simp only [prefixBad, dif_pos hi, firstPrefixBad, List.mem_map]
    refine ⟨fun _ => false, ?_, ?_⟩
    · simp
    · simp [pointIndicator, falseAt, Fin.prod_univ_two]
  · simp only [prefixBad, dif_pos hi, firstPrefixBad, List.mem_map]
    refine ⟨fun _ => true, ?_, ?_⟩
    · simp
    · simp [pointIndicator, falseAt, Fin.prod_univ_two]

/-- The first-prefix defect has a degree-one, zero-preserving source certificate. -/
theorem firstPrefixDefect_certificate (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : i.val = 0 ∨ blockStart i = true) :
    ∃ C : JointPoly m blockStart, C.totalDegree ≤ 1 ∧
      MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
      MvPolynomial.aeval (substituteGenerators m blockStart) C =
        1 + X (yVar m i) + X (pVar m i) := by
  let a := (1 + X (yVar m i)) * (1 + X (pVar m i))
  let b := X (yVar m i) * X (pVar m i)
  have ha : a ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i a
      (firstPrefixClauses_present m blockStart i hi).1
  have hb : b ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i b
      (firstPrefixClauses_present m blockStart i hi).2
  let A := generatorPlaceholder m blockStart a ha
  let B := generatorPlaceholder m blockStart b hb
  refine ⟨A + B, ?_, ?_, ?_⟩
  · calc
      _ ≤ max A.totalDegree B.totalDegree := MvPolynomial.totalDegree_add A B
      _ ≤ 1 := max_le
        (generatorPlaceholder_degree m blockStart a ha)
        (generatorPlaceholder_degree m blockStart b hb)
  · rw [map_add]
    change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart b hb) = 0
    rw [generatorPlaceholder_zero, generatorPlaceholder_zero, add_zero]
  · rw [map_add]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) =
      1 + X (yVar m i) + X (pVar m i)
    rw [generatorPlaceholder_actual, generatorPlaceholder_actual]
    exact firstPrefixIndicatorSum _ _

/-- Each of the four false continuing-prefix rows is an original clause. -/
theorem laterPrefixClauses_present (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : ¬ (i.val = 0 ∨ blockStart i = true)) :
    let prev := X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
    let y := X (yVar m i)
    let p := X (pVar m i)
    (1 + prev) * (1 + y) * p ∈ prefixBad m blockStart i ∧
    (1 + prev) * y * p ∈ prefixBad m blockStart i ∧
    prev * (1 + y) * (1 + p) ∈ prefixBad m blockStart i ∧
    prev * y * p ∈ prefixBad m blockStart i := by
  dsimp only
  simp only [prefixBad, dif_neg hi, laterPrefixBad, List.mem_map]
  constructor
  · refine ⟨fun j => decide (j.val = 2), ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]
  constructor
  · refine ⟨fun j => decide (j.val ≠ 0), ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]
  constructor
  · refine ⟨fun j => decide (j.val = 0), ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]
  · refine ⟨fun _ => true, ?_, ?_⟩
    · simp [prefixOK]
    · simp [pointIndicator, falseAt, Fin.prod_univ_three]

/-- Every continuation defect also has a degree-one source certificate. -/
theorem laterPrefixDefect_certificate (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : ¬ (i.val = 0 ∨ blockStart i = true)) :
    ∃ C : JointPoly m blockStart, C.totalDegree ≤ 1 ∧
      MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
      MvPolynomial.aeval (substituteGenerators m blockStart) C =
        X (pVar m i) +
          X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩) * (1 + X (yVar m i)) := by
  let prev := X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
  let y := X (yVar m i)
  let p := X (pVar m i)
  let a := (1 + prev) * (1 + y) * p
  let b := (1 + prev) * y * p
  let c := prev * (1 + y) * (1 + p)
  let d := prev * y * p
  have hc := laterPrefixClauses_present m blockStart i hi
  have ha : a ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i a hc.1
  have hb : b ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i b hc.2.1
  have hcc : c ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i c hc.2.2.1
  have hd : d ∈ originalGenerators m blockStart :=
    prefixClause_mem_generators m blockStart i d hc.2.2.2
  let A := generatorPlaceholder m blockStart a ha
  let B := generatorPlaceholder m blockStart b hb
  let C := generatorPlaceholder m blockStart c hcc
  let D := generatorPlaceholder m blockStart d hd
  have hA : A.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart a ha
  have hB : B.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart b hb
  have hC : C.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart c hcc
  have hD : D.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart d hd
  have hAB : (A+B).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add A B).trans (max_le hA hB)
  have hABC : (A+B+C).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add (A+B) C).trans (max_le hAB hC)
  refine ⟨A+B+C+D, (MvPolynomial.totalDegree_add (A+B+C) D).trans (max_le hABC hD), ?_, ?_⟩
  · rw [map_add, map_add, map_add]
    change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart b hb) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart c hcc) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart d hd) = 0
    rw [generatorPlaceholder_zero, generatorPlaceholder_zero,
      generatorPlaceholder_zero, generatorPlaceholder_zero]
    simp
  · rw [map_add, map_add, map_add]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart a ha) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart c hcc) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart d hd) = p + prev * (1+y)
    rw [generatorPlaceholder_actual, generatorPlaceholder_actual,
      generatorPlaceholder_actual, generatorPlaceholder_actual]
    exact laterPrefixIndicatorSum prev y p

/-- Original x/y/p variables remain unchanged under both IPS substitutions. -/
def jointSourceVariable (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) : JointPoly m blockStart := MvPolynomial.X (Sum.inl v)

theorem jointSourceVariable_zero (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) :
    MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (jointSourceVariable m blockStart v) = X v :=
  MvPolynomial.aeval_X (R := F2) (zeroPlaceholders m blockStart) (Sum.inl v)

theorem jointSourceVariable_actual (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) :
    MvPolynomial.aeval (substituteGenerators m blockStart)
      (jointSourceVariable m blockStart v) = X v :=
  MvPolynomial.aeval_X (R := F2) (substituteGenerators m blockStart) (Sum.inl v)

theorem jointSourceVariable_degree (m : ℕ) (blockStart : Fin m → Bool)
    (v : Fin (2*m+1)) : (jointSourceVariable m blockStart v).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_X _).le

theorem branch_mem_generators (m : ℕ) (blockStart : Fin m → Bool) (i : Fin m) :
    X (xVar m) * X (yVar m i) ∈ originalGenerators m blockStart := by
  have hbranch : X (xVar m) * X (yVar m i) ∈
      Finset.univ.toList.map (fun j : Fin m => X (xVar m) * X (yVar m j)) :=
    List.mem_map.mpr ⟨i, by simp, rfl⟩
  simp only [originalGenerators, List.mem_append]
  tauto

/-- Degree-two derivation of x times the failure of a block prefix. -/
def HasBlockPrefixCertificate (m : ℕ) (blockStart : Fin m → Bool) (i : Fin m) : Prop :=
  ∃ C : JointPoly m blockStart, C.totalDegree ≤ 2 ∧
    MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
    MvPolynomial.aeval (substituteGenerators m blockStart) C =
      X (xVar m) * (1 + X (pVar m i))

theorem blockPrefixCertificate_start (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : i.val = 0 ∨ blockStart i = true) :
    HasBlockPrefixCertificate m blockStart i := by
  obtain ⟨D, hDdeg, hDzero, hDactual⟩ := firstPrefixDefect_certificate m blockStart i hi
  let x := jointSourceVariable m blockStart (xVar m)
  let b := X (xVar m) * X (yVar m i)
  have hb : b ∈ originalGenerators m blockStart := branch_mem_generators m blockStart i
  let B := generatorPlaceholder m blockStart b hb
  refine ⟨x * D + B, ?_, ?_, ?_⟩
  · have hprod : (x * D).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul x D).trans
        (by have hx : x.totalDegree ≤ 1 :=
              jointSourceVariable_degree m blockStart (xVar m)
            omega)
    have hB : B.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart b hb
    exact (MvPolynomial.totalDegree_add (x * D) B).trans
      (max_le hprod (by omega))
  · rw [map_add, map_mul, hDzero, mul_zero]
    change 0 + MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (generatorPlaceholder m blockStart b hb) = 0
    rw [generatorPlaceholder_zero]
    simp
  · rw [map_add, map_mul, hDactual]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (jointSourceVariable m blockStart (xVar m)) *
        (1 + X (yVar m i) + X (pVar m i)) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) =
        X (xVar m) * (1 + X (pVar m i))
    rw [jointSourceVariable_actual, generatorPlaceholder_actual]
    symm
    convert firstPrefixStep (X (xVar m)) (X (yVar m i)) (X (pVar m i)) using 1 <;>
      simp [b, add_comm]

/-- Continue the degree-two block derivation across a non-start position. -/
theorem blockPrefixCertificate_step (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) (hi : ¬ (i.val = 0 ∨ blockStart i = true))
    (hprev : HasBlockPrefixCertificate m blockStart
      ⟨i.val - 1, by have := i.isLt; omega⟩) :
    HasBlockPrefixCertificate m blockStart i := by
  obtain ⟨P, hPdeg, hPzero, hPactual⟩ := hprev
  obtain ⟨D, hDdeg, hDzero, hDactual⟩ := laterPrefixDefect_certificate m blockStart i hi
  let x := jointSourceVariable m blockStart (xVar m)
  let p := jointSourceVariable m blockStart
    (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
  let b := X (xVar m) * X (yVar m i)
  have hb : b ∈ originalGenerators m blockStart := branch_mem_generators m blockStart i
  let B := generatorPlaceholder m blockStart b hb
  refine ⟨P + p * B + x * D, ?_, ?_, ?_⟩
  · have hp : p.totalDegree ≤ 1 := jointSourceVariable_degree m blockStart _
    have hx : x.totalDegree ≤ 1 := jointSourceVariable_degree m blockStart _
    have hB : B.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart b hb
    have hpb : (p * B).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul p B).trans (by omega)
    have hxd : (x * D).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul x D).trans (by omega)
    have hsum : (P + p * B).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add P (p * B)).trans (max_le hPdeg hpb)
    exact (MvPolynomial.totalDegree_add (P + p * B) (x * D)).trans (max_le hsum hxd)
  · rw [map_add, map_add, map_mul, map_mul, hPzero, hDzero, mul_zero]
    change 0 + MvPolynomial.aeval (zeroPlaceholders m blockStart) p *
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart b hb) + 0 = 0
    rw [generatorPlaceholder_zero]
    simp
  · rw [map_add, map_add, map_mul, map_mul, hPactual, hDactual]
    change X (xVar m) *
        (1 + X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (jointSourceVariable m blockStart
          (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)) *
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart b hb) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (jointSourceVariable m blockStart (xVar m)) *
        (X (pVar m i) +
          X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩) * (1 + X (yVar m i))) =
      X (xVar m) * (1 + X (pVar m i))
    rw [jointSourceVariable_actual, generatorPlaceholder_actual, jointSourceVariable_actual]
    symm
    exact laterPrefixStep _ _ _ _

/-- Every block prefix has a degree-two derivation, independently of its length. -/
theorem blockPrefixCertificate_all (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : HasBlockPrefixCertificate m blockStart i := by
  have hall : ∀ n, ∀ hn : n < m,
      HasBlockPrefixCertificate m blockStart ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      let j : Fin m := ⟨n, hn⟩
      by_cases hj : j.val = 0 ∨ blockStart j = true
      · exact blockPrefixCertificate_start m blockStart j hj
      · apply blockPrefixCertificate_step m blockStart j hj
        have hlt : n - 1 < n := by
          have hn0 : n ≠ 0 := by
            intro h
            exact hj (Or.inl h)
          omega
        exact ih (n - 1) hlt (by omega)
  exact hall i.val i.isLt

/-- A list of block tails, interpreted in the original polynomial ring. -/
def tailListProduct (m : ℕ) (tails : List (Fin m)) : Poly (2*m+1) :=
  (tails.map fun i => X (pVar m i)).prod

theorem blockTailTelescope_step {n : ℕ} (x p r : Poly n) :
    x * (1 + p * r) = x * (1 + p) + p * (x * (1 + r)) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- Tails telescope using only their individual degree-two certificates. -/
theorem groupedTailList_certificate (m : ℕ) (blockStart : Fin m → Bool)
    (tails : List (Fin m)) :
    ∃ C : JointPoly m blockStart, C.totalDegree ≤ tails.length + 1 ∧
      MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
      MvPolynomial.aeval (substituteGenerators m blockStart) C =
        X (xVar m) * (1 + tailListProduct m tails) := by
  induction tails with
  | nil =>
      have h2 : (2 : Poly (2*m+1)) = 0 := by
        change ((2 : ℕ) : Poly (2*m+1)) = 0
        rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
      refine ⟨0, by simp, by simp, ?_⟩
      simp only [map_zero, tailListProduct, List.map_nil, List.prod_nil]
      rw [show (1 : Poly (2*m+1)) + 1 = 2 by norm_num, h2]
      simp
  | cons i tails ih =>
      obtain ⟨H, hHdeg, hHzero, hHactual⟩ := blockPrefixCertificate_all m blockStart i
      obtain ⟨T, hTdeg, hTzero, hTactual⟩ := ih
      let P := jointSourceVariable m blockStart (pVar m i)
      refine ⟨H + P*T, ?_, ?_, ?_⟩
      · have hP : P.totalDegree ≤ 1 := jointSourceVariable_degree m blockStart (pVar m i)
        have hPT : (P*T).totalDegree ≤ tails.length + 2 :=
          (MvPolynomial.totalDegree_mul P T).trans (by omega)
        simpa only [List.length_cons] using
          (MvPolynomial.totalDegree_add H (P*T)).trans (max_le (by omega) hPT)
      · rw [map_add, map_mul, hHzero, hTzero, mul_zero, add_zero]
      · rw [map_add, map_mul, hHactual, hTactual]
        change X (xVar m) * (1 + X (pVar m i)) +
          MvPolynomial.aeval (substituteGenerators m blockStart)
            (jointSourceVariable m blockStart (pVar m i)) *
            (X (xVar m) * (1 + tailListProduct m tails)) =
          X (xVar m) * (1 + X (pVar m i) * tailListProduct m tails)
        rw [jointSourceVariable_actual]
        exact (blockTailTelescope_step _ _ _).symm

theorem blockTailListProduct_eq (m : ℕ) (blockStart : Fin m → Bool) :
    tailListProduct m (blockEnds m blockStart).toList =
      ∏ i ∈ blockEnds m blockStart, blockTailPolynomial m i := by
  unfold tailListProduct blockTailPolynomial
  rw [Finset.prod_eq_multiset_prod]
  exact Multiset.prod_map_toList (blockEnds m blockStart).val (fun i => X (pVar m i))

theorem unit_mem_generators (m : ℕ) (blockStart : Fin m → Bool) :
    1 + X (xVar m) ∈ originalGenerators m blockStart := by
  simp [originalGenerators]

theorem groupFallback_mem_generators (m : ℕ) (blockStart : Fin m → Bool) :
    groupedFallback m blockStart ∈ originalGenerators m blockStart := by
  simp [originalGenerators]

theorem completeGroupedCertificateIdentity {n : ℕ} (x t : Poly n) :
    (1 + x) + x * t + x * (1 + t) = 1 := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  rw [h2]
  simp

/-- All valid partitions admit an IPS refutation with joint source degree at most k+1. -/
theorem groupedStar_degree_at_most_succ (m : ℕ) (blockStart : Fin m → Bool)
    (hshape : BlockShape m blockStart) :
    IPSDegreeAtMost m blockStart (blockCount m blockStart + 1) := by
  rcases hshape with ⟨hm, hfirst⟩
  let tails := (blockEnds m blockStart).toList
  have hlen : tails.length = blockCount m blockStart := by
    rw [Finset.length_toList, blockEnds_card_eq_starts blockStart hm hfirst]
    rfl
  obtain ⟨T, hTdeg, hTzero, hTactual⟩ := groupedTailList_certificate m blockStart tails
  let u := 1 + X (xVar m)
  let g := groupedFallback m blockStart
  have hu : u ∈ originalGenerators m blockStart := unit_mem_generators m blockStart
  have hg : g ∈ originalGenerators m blockStart := groupFallback_mem_generators m blockStart
  let U := generatorPlaceholder m blockStart u hu
  let G := generatorPlaceholder m blockStart g hg
  refine ⟨U + G + T, ⟨?_, ?_⟩, ?_⟩
  · rw [map_add, map_add, hTzero]
    change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart u hu) +
      MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (generatorPlaceholder m blockStart g hg) + 0 = 0
    rw [generatorPlaceholder_zero, generatorPlaceholder_zero]
    simp
  · rw [map_add, map_add, hTactual]
    change MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart u hu) +
      MvPolynomial.aeval (substituteGenerators m blockStart)
        (generatorPlaceholder m blockStart g hg) +
      X (xVar m) * (1 + tailListProduct m tails) = 1
    rw [generatorPlaceholder_actual, generatorPlaceholder_actual]
    change (1 + X (xVar m)) + groupedFallback m blockStart +
      X (xVar m) * (1 + tailListProduct m (blockEnds m blockStart).toList) = 1
    rw [blockTailListProduct_eq]
    exact completeGroupedCertificateIdentity _ _
  · have hU : U.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart u hu
    have hG : G.totalDegree ≤ 1 := generatorPlaceholder_degree m blockStart g hg
    have hUG : (U + G).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add U G).trans (max_le hU hG)
    have hT : T.totalDegree ≤ blockCount m blockStart + 1 := by omega
    exact (MvPolynomial.totalDegree_add (U + G) T).trans
      (max_le (by omega) hT)

end
end P06GroupedStar

-- Source module: GroupedLower
namespace P06GroupedStar

open Classical

/-- Every IPS certificate has positive joint total degree. -/
theorem ipsDegreeAtLeast_one (m : ℕ) (blockStart : Fin m → Bool) :
    IPSDegreeAtLeast m blockStart 1 := by
  intro C hC
  by_contra h
  have hdeg : C.totalDegree = 0 := by omega
  have hconst : C = MvPolynomial.C (C.coeff 0) := by
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg)
  rcases hC with ⟨hzero, hone⟩
  rw [hconst] at hzero hone
  simp only [MvPolynomial.aeval_C] at hzero hone
  rw [hzero] at hone
  exact one_ne_zero hone.symm

noncomputable section

/-- The source-variable restriction to the block-index cube. -/
def groupedCubeSource {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) :
    Fin (2 * m + 1) → F2 :=
  fun v =>
    if hv : v.val = 0 then 1
    else if hy : v.val ≤ m then
      let i : Fin m := ⟨v.val - 1, by omega⟩
      if blockStart i then 1 + q (positionBlock blockStart hm hfirst i) else 0
    else
      let i : Fin m := ⟨v.val - (m + 1), by omega⟩
      q (positionBlock blockStart hm hfirst i)

theorem groupedCubeSource_x {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) :
    groupedCubeSource blockStart hm hfirst q (xVar m) = 1 := by
  simp [groupedCubeSource, xVar]

theorem groupedCubeSource_y {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    groupedCubeSource blockStart hm hfirst q (yVar m i) =
      if blockStart i then 1 + q (positionBlock blockStart hm hfirst i) else 0 := by
  simp [groupedCubeSource, yVar]

theorem groupedCubeSource_p {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    groupedCubeSource blockStart hm hfirst q (pVar m i) =
      q (positionBlock blockStart hm hfirst i) := by
  simp [groupedCubeSource, pVar]

/-- The affine-polynomial form of the cube source substitution. -/
noncomputable def groupedCubeSourcePoly {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true) :
    Fin (2 * m + 1) → Poly (blockCount m blockStart) :=
  fun v =>
    if hv : v.val = 0 then 1
    else if hy : v.val ≤ m then
      let i : Fin m := ⟨v.val - 1, by omega⟩
      if blockStart i then
        1 + X (positionBlock blockStart hm hfirst i)
      else 0
    else
      let i : Fin m := ⟨v.val - (m + 1), by omega⟩
      X (positionBlock blockStart hm hfirst i)

theorem groupedCubeSourcePoly_eval {m : ℕ} (blockStart : Fin m → Bool)
    (hm : 0 < m) (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (v : Fin (2 * m + 1)) :
    MvPolynomial.eval q (groupedCubeSourcePoly blockStart hm hfirst v) =
      groupedCubeSource blockStart hm hfirst q v := by
  by_cases hv : v.val = 0
  · simp [groupedCubeSourcePoly, groupedCubeSource, hv]
  · by_cases hy : v.val ≤ m
    · let i : Fin m := ⟨v.val - 1, by omega⟩
      by_cases hstart : blockStart i
      · simp [groupedCubeSourcePoly, groupedCubeSource, hv, hy, i, hstart, X]
      · simp [groupedCubeSourcePoly, groupedCubeSource, hv, hy, i, hstart, X]
    · simp [groupedCubeSourcePoly, groupedCubeSource, hv, hy, X]

theorem groupedCube_one_add_X_degree {k : ℕ} (j : Fin k) :
    (1 + X j : Poly k).totalDegree ≤ 1 := by
  have hx : (X j : Poly k).totalDegree = 1 := MvPolynomial.totalDegree_X j
  calc
    _ ≤ max (MvPolynomial.totalDegree (1 : Poly k))
        (MvPolynomial.totalDegree (X j)) := MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := by simp [hx]

theorem groupedCubeSourcePoly_degree {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true) (v : Fin (2 * m + 1)) :
    (groupedCubeSourcePoly blockStart hm hfirst v).totalDegree ≤ 1 := by
  unfold groupedCubeSourcePoly
  split_ifs with hv hy
  · simp
  · dsimp
    split_ifs with hstart
    · exact groupedCube_one_add_X_degree _
    · simp
  · exact le_of_eq (MvPolynomial.totalDegree_X _)

/-- At a block start the source restriction satisfies pᵢ + yᵢ = 1. -/
theorem groupedCube_firstPrefix_relation {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (i : Fin m) (hstart : i.val = 0 ∨ blockStart i = true) :
    groupedCubeSource blockStart hm hfirst q (pVar m i) +
      groupedCubeSource blockStart hm hfirst q (yVar m i) = 1 := by
  have hi : blockStart i = true := by
    rcases hstart with hz | hs
    · have heq : i = ⟨0, hm⟩ := Fin.ext hz
      simpa [heq] using hfirst
    · exact hs
  rw [groupedCubeSource_p, groupedCubeSource_y, if_pos hi]
  have hadd : q (positionBlock blockStart hm hfirst i) +
      (1 + q (positionBlock blockStart hm hfirst i)) = 1 := by
    calc
      _ = (q (positionBlock blockStart hm hfirst i) +
        q (positionBlock blockStart hm hfirst i)) + 1 := by ac_rfl
      _ = 1 := by rw [ZModModule.add_self]; simp
  exact hadd

/-- Away from starts, adjacent source prefix variables agree and yᵢ is zero. -/
theorem groupedCube_laterPrefix_relation {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (i : Fin m) (hnot : blockStart i = false) :
    (groupedCubeSource blockStart hm hfirst q
      (pVar m ⟨i.val - 1, by
        have hpos : 0 < i.val := by
          by_contra hz
          have : i.val = 0 := Nat.eq_zero_of_not_pos hz
          have heq : i = ⟨0, hm⟩ := Fin.ext this
          simp [heq, hfirst] at hnot
        omega⟩)) *
      (1 + groupedCubeSource blockStart hm hfirst q (yVar m i)) =
      groupedCubeSource blockStart hm hfirst q (pVar m i) := by
  have hpos : 0 < i.val := by
    by_contra hz
    have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
    have heq : i = ⟨0, hm⟩ := Fin.ext hzero
    simp [heq, hfirst] at hnot
  have hrank := positionBlock_same_without_start blockStart hm hfirst i hpos hnot
  rw [groupedCubeSource_p, groupedCubeSource_y, groupedCubeSource_p]
  simp [hnot]
  rw [hrank]

theorem groupedCube_boolAxiom_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (v : Fin (2 * m + 1)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (boolAxiom v) = 0 := by
  have hbool (a : F2) : a * a + a = 0 := by
    fin_cases a <;> decide
  simp only [boolAxiom, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    X, MvPolynomial.eval_X]
  exact hbool _

theorem groupedCube_unit_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (1 + X (xVar m)) = 0 := by
  simp [X, MvPolynomial.eval_add, groupedCubeSource_x, ZModModule.add_self]

theorem groupedCube_branch_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (X (xVar m) * X (yVar m i)) =
        if blockStart i then 1 + q (positionBlock blockStart hm hfirst i) else 0 := by
  rw [MvPolynomial.eval_mul]
  simp [X, groupedCubeSource_x, groupedCubeSource_y]


theorem groupedCube_pointIndicator_ne_zero_iff {n t : ℕ}
    (f : Fin n → F2) (vars : Fin t → Fin n) (a : Fin t → Bool) :
    MvPolynomial.eval f (pointIndicator vars a) ≠ 0 ↔
      ∀ j, (if a j then f (vars j) else 1 + f (vars j)) ≠ 0 := by
  letI : NoZeroDivisors F2 := ⟨by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((by decide : (1 : F2) * 1 ≠ 0) hxy)⟩
  simp only [pointIndicator, MvPolynomial.eval_prod, falseAt]
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ]
  constructor
  · intro h j
    specialize h j
    by_cases hj : a j <;> simpa [hj, X] using h
  · intro h j
    specialize h j
    by_cases hj : a j <;> simpa [hj, X] using h

theorem groupedCube_factor_nezero {a : F2} {b : Bool}
    (h : (if b then a else 1 + a) ≠ 0) :
    a = if b then 1 else 0 := by
  cases b with
  | false =>
    fin_cases a
    · rfl
    · have hh : (1 : F2) + 1 = 0 := by decide
      exact False.elim (h hh)
  | true =>
    fin_cases a
    · exact False.elim (h (by decide))
    · rfl

private theorem groupedCube_firstBadPoint_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hstart : i.val = 0 ∨ blockStart i = true)
    (a : Fin 2 → Bool)
    (ha : a ∈ Finset.univ.filter fun a : Fin 2 → Bool => a 1 != !a 0) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (pointIndicator (fun j => if j.val = 0 then yVar m i else pVar m i) a) = 0 := by
  by_contra hne
  have hmatch := (groupedCube_pointIndicator_ne_zero_iff
    (groupedCubeSource blockStart hm hfirst q)
    (fun j => if j.val = 0 then yVar m i else pVar m i) a).mp hne
  have hy : groupedCubeSource blockStart hm hfirst q (yVar m i) =
      if a 0 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 0)
  have hp : groupedCubeSource blockStart hm hfirst q (pVar m i) =
      if a 1 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 1)
  have hrel := groupedCube_firstPrefix_relation blockStart hm hfirst q i hstart
  rw [hy, hp] at hrel
  have hgood : a 1 = !a 0 := by
    cases h0 : a 0 <;> cases h1 : a 1 <;>
      simp_all [ZModModule.add_self]
  have hbad : a 1 ≠ !a 0 := by
    simpa using (Finset.mem_filter.mp ha).2
  exact hbad hgood

private theorem groupedCube_laterBadPoint_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hnot : blockStart i = false) (a : Fin 3 → Bool)
    (ha : a ∈ Finset.univ.filter fun a : Fin 3 → Bool =>
      !prefixOK (a 0) (a 1) (a 2)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (pointIndicator (fun j =>
        if j.val = 0 then pVar m ⟨i.val - 1, by
          have hpos : 0 < i.val := by
            by_contra hz
            have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
            have heq : i = ⟨0, hm⟩ := Fin.ext hzero
            simp [heq, hfirst] at hnot
          omega⟩
        else if j.val = 1 then yVar m i else pVar m i) a) = 0 := by
  by_contra hne
  have hmatch := (groupedCube_pointIndicator_ne_zero_iff
    (groupedCubeSource blockStart hm hfirst q)
    (fun j => if j.val = 0 then pVar m ⟨i.val - 1, by
      have hpos : 0 < i.val := by
        by_contra hz
        have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
        have heq : i = ⟨0, hm⟩ := Fin.ext hzero
        simp [heq, hfirst] at hnot
      omega⟩ else if j.val = 1 then yVar m i else pVar m i) a).mp hne
  have hp0 : groupedCubeSource blockStart hm hfirst q
      (pVar m ⟨i.val - 1, by
        have hpos : 0 < i.val := by
          by_contra hz
          have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
          have heq : i = ⟨0, hm⟩ := Fin.ext hzero
          simp [heq, hfirst] at hnot
        omega⟩) = if a 0 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 0)
  have hy : groupedCubeSource blockStart hm hfirst q (yVar m i) =
      if a 1 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 1)
  have hp1 : groupedCubeSource blockStart hm hfirst q (pVar m i) =
      if a 2 then 1 else 0 := by
    simpa using groupedCube_factor_nezero (hmatch 2)
  have hrel := groupedCube_laterPrefix_relation blockStart hm hfirst q i hnot
  rw [hp0, hy, hp1] at hrel
  have hgood : prefixOK (a 0) (a 1) (a 2) := by
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp_all [prefixOK, ZModModule.add_self]
  have hbad := (Finset.mem_filter.mp ha).2
  simp [hgood] at hbad

private theorem groupedCube_firstPrefixBad_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hstart : i.val = 0 ∨ blockStart i = true)
    (g : Poly (2 * m + 1)) (hg : g ∈ firstPrefixBad m i) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  apply groupedCube_firstBadPoint_eval blockStart hm hfirst q i hstart a
  simpa using ha

private theorem groupedCube_laterPrefixBad_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m)
    (hnot : blockStart i = false) (g : Poly (2 * m + 1))
    (hg : g ∈ laterPrefixBad m i (by
      have hpos : 0 < i.val := by
        by_contra hz
        have hzero : i.val = 0 := Nat.eq_zero_of_not_pos hz
        have heq : i = ⟨0, hm⟩ := Fin.ext hzero
        simp [heq, hfirst] at hnot
      exact hpos)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  apply groupedCube_laterBadPoint_eval blockStart hm hfirst q i hnot a
  simpa using ha

private theorem groupedCube_prefixBad_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (i : Fin m) (g : Poly (2 * m + 1)) (hg : g ∈ prefixBad m blockStart i) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  unfold prefixBad at hg
  split_ifs at hg with h
  · exact groupedCube_firstPrefixBad_eval blockStart hm hfirst q i h g hg
  · have hnot : blockStart i = false := by
      cases hi : blockStart i with
      | false => rfl
      | true => exact False.elim (h (Or.inr hi))
    exact groupedCube_laterPrefixBad_eval blockStart hm hfirst q i hnot g hg

private theorem groupedCube_prefixFlatMap_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (g : Poly (2 * m + 1))
    (hg : g ∈ Finset.univ.toList.flatMap (prefixBad m blockStart)) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q) g = 0 := by
  obtain ⟨i, hi, hgi⟩ := List.mem_flatMap.mp hg
  exact groupedCube_prefixBad_eval blockStart hm hfirst q i g hgi

/-- The global fallback vanishes whenever at least one block coordinate is 0. -/
theorem groupedCube_globalFallback_eq_zero {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (globalFallback m) = 0 := by
  obtain ⟨i, hi, hbi⟩ :=
    positionBlock_surjective_on_starts blockStart hm hfirst b
  unfold globalFallback
  rw [MvPolynomial.eval_mul]
  simp only [X, MvPolynomial.eval_X, groupedCubeSource_x]
  rw [MvPolynomial.eval_prod]
  simp only [one_mul]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [groupedCubeSource_y, hi, hbi, hb, ZModModule.add_self]

/-- The grouped fallback vanishes whenever a block coordinate is 0. -/
theorem groupedCube_groupedFallback_eq_zero {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0) :
    MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (groupedFallback m blockStart) = 0 := by
  obtain ⟨i, hi, hbi⟩ :=
    positionBlock_surjective_on_ends blockStart hm hfirst b
  unfold groupedFallback
  rw [MvPolynomial.eval_mul]
  simp only [X, MvPolynomial.eval_X, groupedCubeSource_x]
  rw [MvPolynomial.eval_prod]
  simp only [one_mul]
  apply Finset.prod_eq_zero hi
  simp [blockTailPolynomial, X, groupedCubeSource_p, hbi, hb]

def groupedCubePrefixClauseCount (m : ℕ) (blockStart : Fin m → Bool) : ℕ :=
  (Finset.univ.toList.flatMap (prefixBad m blockStart)).length

theorem groupedCube_originalGenerators_length (m : ℕ) (blockStart : Fin m → Bool) :
    (originalGenerators m blockStart).length =
      (2 * m + 1) + 1 + m +
        groupedCubePrefixClauseCount m blockStart + 2 := by
  simp [originalGenerators, groupedCubePrefixClauseCount]
  omega

def groupedCubeBranchPlaceholderIndex {m : ℕ} {blockStart : Fin m → Bool}
    (i : Fin m) : Fin (originalGenerators m blockStart).length :=
  ⟨2 * m + 2 + i.val, by
    rw [groupedCube_originalGenerators_length]
    omega⟩

noncomputable def groupedCubeBranchListIndex {m : ℕ} (hm : 0 < m) (j : ℕ) : Fin m :=
  Finset.univ.toList.getD j ⟨0, hm⟩

noncomputable def groupedCubePlaceholderPoly {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (j : Fin (originalGenerators m blockStart).length) :
    Poly (blockCount m blockStart) :=
  if hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2 then
    let i := groupedCubeBranchListIndex hm (j.val - (2 * m + 2))
    if blockStart i then 1 + X (positionBlock blockStart hm hfirst i) else 0
  else 0

theorem groupedCubePlaceholderPoly_degree {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (j : Fin (originalGenerators m blockStart).length) :
    (groupedCubePlaceholderPoly blockStart hm hfirst j).totalDegree ≤ 1 := by
  unfold groupedCubePlaceholderPoly
  split_ifs with hbranch
  · dsimp
    split_ifs
    · exact groupedCube_one_add_X_degree _
    · simp
  · simp

noncomputable def groupedCubeFormalSubstitution {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true) :
    jointVariables m blockStart → Poly (blockCount m blockStart)
  | Sum.inl v => groupedCubeSourcePoly blockStart hm hfirst v
  | Sum.inr j => groupedCubePlaceholderPoly blockStart hm hfirst j

theorem groupedCubeFormalSubstitution_degree {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (v : jointVariables m blockStart) :
    (groupedCubeFormalSubstitution blockStart hm hfirst v).totalDegree ≤ 1 := by
  cases v with
  | inl v => exact groupedCubeSourcePoly_degree blockStart hm hfirst v
  | inr j => exact groupedCubePlaceholderPoly_degree blockStart hm hfirst j

theorem groupedCubeFormalSubstitution_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (C : JointPoly m blockStart) :
    MvPolynomial.eval q
        (MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C) =
      MvPolynomial.eval₂ (RingHom.id F2)
        (fun v => MvPolynomial.eval q
          (groupedCubeFormalSubstitution blockStart hm hfirst v)) C := by
  change MvPolynomial.eval q
      (MvPolynomial.eval₂ MvPolynomial.C
        (groupedCubeFormalSubstitution blockStart hm hfirst) C) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval q).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  have hvars :
      (MvPolynomial.eval q) ∘
        groupedCubeFormalSubstitution blockStart hm hfirst =
        fun v => MvPolynomial.eval q
          (groupedCubeFormalSubstitution blockStart hm hfirst v) := rfl
  rw [hcoeff, hvars]

theorem groupedCubePlaceholderPoly_branch_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2) (i : Fin m) :
    MvPolynomial.eval q
      (groupedCubePlaceholderPoly blockStart hm hfirst
        (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i)) =
      let b := groupedCubeBranchListIndex hm i.val
      if blockStart b then 1 + q (positionBlock blockStart hm hfirst b) else 0 := by
  let b := groupedCubeBranchListIndex hm i.val
  have hbranch : 2 * m + 2 ≤
      (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i).val ∧
      (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i).val < 3 * m + 2 := by
    simp [groupedCubeBranchPlaceholderIndex]
    omega
  have hsmall : 2 * m + 2 + i.val < 3 * m + 2 := by omega
  unfold groupedCubePlaceholderPoly
  rw [dif_pos hbranch]
  dsimp [groupedCubeBranchPlaceholderIndex]
  have hoff : 2 * m + 2 + i.val - (2 * m + 2) = i.val := by omega
  rw [hoff]
  change MvPolynomial.eval q
      (if blockStart b then 1 + X (positionBlock blockStart hm hfirst b) else 0) =
    if blockStart b then 1 + q (positionBlock blockStart hm hfirst b) else 0
  by_cases hs : blockStart b <;> simp [hs, X]

theorem groupedCube_branchSlot_generator {m : ℕ} {blockStart : Fin m → Bool}
    (hm : 0 < m) (i : Fin m) :
    (originalGenerators m blockStart).getD
      (groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i).val 0 =
      X (xVar m) *
        X (yVar m (groupedCubeBranchListIndex hm i.val)) := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun j : Fin m =>
    X (xVar m) * X (yVar m j)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : (A ++ [1 + X (xVar m)]).length = 2 * m + 2 := by
    simp [hA]
  have hbefore : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have houter :
      2 * m + 2 + i.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    simp [hbefore]
    omega
  have hmiddle :
      2 * m + 2 + i.val < ((A ++ [1 + X (xVar m)]) ++ B).length := by
    rw [hbefore]
    omega
  have hprefix : (A ++ [1 + X (xVar m)]).length ≤ 2 * m + 2 + i.val := by
    rw [hAB]
    omega
  change (((A ++ [1 + X (xVar m)]) ++ B ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD
      (2 * m + 2 + i.val) 0 = _
  rw [List.getD_append _ _ _ _ houter]
  rw [List.getD_append _ _ _ _ hmiddle]
  rw [List.getD_append_right _ _ _ _ hprefix]
  have hsub : 2 * m + 2 + i.val - (A ++ [1 + X (xVar m)]).length = i.val := by
    rw [hAB]
    omega
  rw [hsub]
  have hget : B.getD i.val 0 = B[i.val] :=
    List.getD_eq_getElem _ _ (by simpa [hB] using i.isLt)
  rw [hget]
  have hlist : (Finset.univ.toList : List (Fin m)).length = m := by simp
  have hindex : groupedCubeBranchListIndex hm i.val = Finset.univ.toList[i.val] := by
    unfold groupedCubeBranchListIndex
    exact List.getD_eq_getElem _ _ (by rw [hlist]; exact i.isLt)
  simp [A, B, P, hindex, X]

theorem groupedCube_getD_mem {α : Type*} (l : List α) (j : ℕ)
    (d : α) (hj : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

theorem groupedCube_prefixSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hlo : 3 * m + 2 ≤ j.val)
    (hhi : j.val < 3 * m + 2 + groupedCubePrefixClauseCount m blockStart) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      Finset.univ.toList.flatMap (prefixBad m blockStart) := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m =>
    X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have hP : P.length = groupedCubePrefixClauseCount m blockStart := rfl
  have hwhole : (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
      3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    rw [List.length_append, hAB, hP]
  have hj : j.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    rw [hwhole]
    exact hhi
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈ P
  rw [List.getD_append _ _ _ _ hj]
  rw [List.getD_append_right _ _ _ _ (by rw [hAB]; exact hlo)]
  apply groupedCube_getD_mem P _ 0
  rw [hP]
  omega

theorem groupedCube_boolSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hj : j.val < 2 * m + 1) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      Finset.univ.toList.map (boolAxiom (n := 2 * m + 1)) := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m =>
    X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have hP : P.length = groupedCubePrefixClauseCount m blockStart := rfl
  have hleft :
      (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
        3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    rw [List.length_append, hAB, hP]
  have hjleft : j.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    rw [hleft]
    omega
  have hjAB : j.val < ((A ++ [1 + X (xVar m)]) ++ B).length := by
    rw [hAB]
    omega
  have hjA : j.val < A.length := by
    rw [hA]
    exact hj
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈ A
  rw [List.getD_append _ _ _ _ hjleft]
  rw [List.getD_append _ _ _ _ hjAB]
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ hjA]
  exact groupedCube_getD_mem A j.val 0 hjA

theorem groupedCube_unitSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hj : j.val = 2 * m + 1) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      [1 + X (xVar m)] := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m =>
    X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hAB : ((A ++ [1 + X (xVar m)]) ++ B).length = 3 * m + 2 := by
    simp [hA, hB]
    omega
  have hP : P.length = groupedCubePrefixClauseCount m blockStart := rfl
  have hleft :
      (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
        3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    rw [List.length_append, hAB, hP]
  have hjleft : j.val < (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length := by
    rw [hleft]
    omega
  have hjAB : j.val < ((A ++ [1 + X (xVar m)]) ++ B).length := by
    rw [hAB]
    omega
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈
      [1 + X (xVar m)]
  rw [List.getD_append _ _ _ _ hjleft]
  rw [List.getD_append _ _ _ _ hjAB]
  rw [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [hA]; omega)]
  rw [hj, hA]
  simp

theorem groupedCube_aeval_degree_le {σ : Type*} {k : ℕ}
    (f : σ → Poly k) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ F2) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, MvPolynomial.aeval_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hprod :
      (d.prod fun i e => f i ^ e).totalDegree ≤
        ∑ i ∈ d.support, d i := by
    calc
      _ ≤ ∑ i ∈ d.support, (f i ^ d i).totalDegree := by
        simpa [Finsupp.prod] using
          (MvPolynomial.totalDegree_finsetProd d.support (fun i => f i ^ d i))
      _ ≤ ∑ i ∈ d.support, d i := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          (f i ^ d i).totalDegree ≤ d i * (f i).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
          _ ≤ d i := by
            have hmul := Nat.mul_le_mul_left (d i) (hf i)
            simpa using hmul
  calc
    _ ≤ (MvPolynomial.C (MvPolynomial.coeff d p) : Poly k).totalDegree +
        (d.prod fun i e => f i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ d.support, d i := by
      apply Nat.add_le_add
      · simp
      · exact hprod
    _ ≤ p.totalDegree := by
      simpa [Finsupp.sum] using MvPolynomial.le_totalDegree (p := p) hd


/-- A non-unit block partition has strictly fewer starts than positions. -/
theorem blockCount_lt_m_of_not_allBlocksAreUnits {m : ℕ}
    (blockStart : Fin m → Bool)
    (hnot : ¬ AllBlocksAreUnits m blockStart) :
    blockCount m blockStart < m := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, blockStart i ≠ true := by
    by_contra h
    apply hnot
    intro i
    by_contra hfalse
    exact h ⟨i, hfalse⟩
  have hsubset : blockStarts m blockStart ⊆ Finset.univ :=
    Finset.subset_univ _
  have hne : blockStarts m blockStart ≠ Finset.univ := by
    intro heq
    have himem : i ∈ blockStarts m blockStart := by
      rw [heq]
      exact Finset.mem_univ _
    exact hi ((Finset.mem_filter.mp himem).2)
  have hstrict : blockStarts m blockStart ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩
  have hcard := Finset.card_lt_card hstrict
  simpa [blockCount] using hcard
/-- Every failure of the unit-block condition is witnessed by an interior
position that continues its preceding block. -/
theorem exists_continuation_of_not_allBlocksAreUnits {m : ℕ}
    (blockStart : Fin m → Bool) (hshape : BlockShape m blockStart)
    (hnot : ¬ AllBlocksAreUnits m blockStart) :
    ∃ i : Fin m, 0 < i.val ∧ blockStart i = false := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, blockStart i ≠ true := by
    by_contra h
    apply hnot
    intro i
    by_contra hfalse
    exact h ⟨i, hfalse⟩
  have hfalse : blockStart i = false := by
    cases hval : blockStart i <;> simp_all
  rcases hshape with ⟨hm, hfirst⟩
  have hpos : 0 < i.val := by
    by_contra hzero
    have hz : i.val = 0 := by omega
    have heq : i = ⟨0, hm⟩ := Fin.ext hz
    rw [heq] at hfalse
    simp [hfirst] at hfalse
  exact ⟨i, hpos, hfalse⟩


/-- In the non-unit case the target degree is exactly one above the
number of blocks; this is the arithmetic bridge used by the classification. -/
theorem classifiedDegree_eq_blockCount_add_one_of_not_allBlocksAreUnits
    (m : ℕ) (blockStart : Fin m → Bool)
    (hnot : ¬ AllBlocksAreUnits m blockStart) :
    classifiedDegree m blockStart = blockCount m blockStart + 1 := by
  simp [classifiedDegree, hnot]


/-- A slot beyond the prefix clauses contains one of the two fallback constraints. -/
theorem groupedCube_fallbackSlot_mem {m : ℕ} {blockStart : Fin m → Bool}
    (j : Fin (originalGenerators m blockStart).length)
    (hlo : 3 * m + 2 + groupedCubePrefixClauseCount m blockStart ≤ j.val) :
    (originalGenerators m blockStart).getD j.val 0 ∈
      [globalFallback m, groupedFallback m blockStart] := by
  let A := Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))
  let B := Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)
  let P := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2 * m + 1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hleft : (((A ++ [1 + X (xVar m)]) ++ B) ++ P).length =
      3 * m + 2 + groupedCubePrefixClauseCount m blockStart := by
    simp [hA, hB, P, groupedCubePrefixClauseCount]
    omega
  change ((((A ++ [1 + X (xVar m)]) ++ B) ++ P) ++
      [globalFallback m, groupedFallback m blockStart]).getD j.val 0 ∈
      [globalFallback m, groupedFallback m blockStart]
  rw [List.getD_append_right _ _ _ _ (by rw [hleft]; exact hlo)]
  apply groupedCube_getD_mem _ _ 0
  have hj : j.val < (2 * m + 1) + 1 + m +
      groupedCubePrefixClauseCount m blockStart + 2 := by
    simpa only [groupedCube_originalGenerators_length] using j.isLt
  rw [hleft]
  simp
  omega

/-- Off the all-one point the affine placeholder restriction agrees with
the actual substituted generator for every constraint. -/
theorem groupedCubePlaceholderPoly_actual_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0)
    (j : Fin (originalGenerators m blockStart).length) :
    MvPolynomial.eval q (groupedCubePlaceholderPoly blockStart hm hfirst j) =
      MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
        ((originalGenerators m blockStart).getD j.val 0) := by
  by_cases hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2
  · let i : Fin m := ⟨j.val - (2 * m + 2), by omega⟩
    have hj : j = groupedCubeBranchPlaceholderIndex (blockStart := blockStart) i := by
      apply Fin.ext
      dsimp [i, groupedCubeBranchPlaceholderIndex]
      omega
    rw [hj, groupedCubePlaceholderPoly_branch_eval,
      groupedCube_branchSlot_generator, groupedCube_branch_eval]
  · have hzero : MvPolynomial.eval q
        (groupedCubePlaceholderPoly blockStart hm hfirst j) = 0 := by
      simp [groupedCubePlaceholderPoly, hbranch]
    rw [hzero]
    by_cases hbool : j.val < 2 * m + 1
    · have hmem := groupedCube_boolSlot_mem j hbool
      obtain ⟨i, _, heq⟩ := List.mem_map.mp hmem
      rw [← heq]
      exact (groupedCube_boolAxiom_eval blockStart hm hfirst q i).symm
    · by_cases hunit : j.val = 2 * m + 1
      · have hmem := groupedCube_unitSlot_mem j hunit
        have heq := List.mem_singleton.mp hmem
        rw [heq]
        exact (groupedCube_unit_eval blockStart hm hfirst q).symm
      · by_cases hprefix :
            j.val < 3 * m + 2 + groupedCubePrefixClauseCount m blockStart
        · have hlo : 3 * m + 2 ≤ j.val := by omega
          exact (groupedCube_prefixFlatMap_eval blockStart hm hfirst q _
            (groupedCube_prefixSlot_mem j hlo hprefix)).symm
        · have hlo : 3 * m + 2 + groupedCubePrefixClauseCount m blockStart ≤ j.val := by omega
          have hmem := groupedCube_fallbackSlot_mem j hlo
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with heq | heq
          · rw [heq]
            exact (groupedCube_globalFallback_eq_zero blockStart hm hfirst q b hb).symm
          · rw [heq]
            exact (groupedCube_groupedFallback_eq_zero blockStart hm hfirst q b hb).symm

/-- At the all-one block assignment every formal placeholder vanishes. -/
theorem groupedCubePlaceholderPoly_one_eval {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (q : Fin (blockCount m blockStart) → F2)
    (hq : ∀ b, q b = 1)
    (j : Fin (originalGenerators m blockStart).length) :
    MvPolynomial.eval q (groupedCubePlaceholderPoly blockStart hm hfirst j) = 0 := by
  unfold groupedCubePlaceholderPoly
  split_ifs with hbranch
  · dsimp only
    split_ifs <;> simp [X, hq, ZModModule.add_self]
  · simp

/-- The restricted certificate is one away from the all-one block point. -/
theorem groupedCube_restriction_eval_nonone {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (C : JointPoly m blockStart) (hC : isIPSCertificate m blockStart C)
    (q : Fin (blockCount m blockStart) → F2)
    (b : Fin (blockCount m blockStart)) (hb : q b = 0) :
    MvPolynomial.eval q
      (MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C) = 1 := by
  rw [groupedCubeFormalSubstitution_eval]
  have hvar : (fun v => MvPolynomial.eval q
      (groupedCubeFormalSubstitution blockStart hm hfirst v)) =
      (fun v => MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
        (substituteGenerators m blockStart v)) := by
    funext v
    cases v with
    | inl v => simp [groupedCubeFormalSubstitution, substituteGenerators,
        groupedCubeSourcePoly_eval, X]
    | inr j => exact groupedCubePlaceholderPoly_actual_eval blockStart hm hfirst q b hb j
  rw [hvar]
  have h := congrArg (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)) hC.2
  change MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (MvPolynomial.eval₂ MvPolynomial.C (substituteGenerators m blockStart) C) = _ at h
  rw [MvPolynomial.eval₂_comp_left] at h
  have hcoeff : (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)).comp
      MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  rw [hcoeff] at h
  simpa only [Function.comp_def, map_one] using h

/-- The restricted certificate vanishes at the all-one block point. -/
theorem groupedCube_restriction_eval_one {m : ℕ}
    (blockStart : Fin m → Bool) (hm : 0 < m)
    (hfirst : blockStart ⟨0, hm⟩ = true)
    (C : JointPoly m blockStart) (hC : isIPSCertificate m blockStart C)
    (q : Fin (blockCount m blockStart) → F2)
    (hq : ∀ b, q b = 1) :
    MvPolynomial.eval q
      (MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C) = 0 := by
  rw [groupedCubeFormalSubstitution_eval]
  have hvar : (fun v => MvPolynomial.eval q
      (groupedCubeFormalSubstitution blockStart hm hfirst v)) =
      (fun v => MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
        (zeroPlaceholders m blockStart v)) := by
    funext v
    cases v with
    | inl v => simp [groupedCubeFormalSubstitution, zeroPlaceholders,
        groupedCubeSourcePoly_eval, X]
    | inr j =>
        simpa [groupedCubeFormalSubstitution, zeroPlaceholders] using
          groupedCubePlaceholderPoly_one_eval blockStart hm hfirst q hq j
  rw [hvar]
  have h := congrArg (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)) hC.1
  change MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)
      (MvPolynomial.eval₂ MvPolynomial.C (zeroPlaceholders m blockStart) C) = _ at h
  rw [MvPolynomial.eval₂_comp_left] at h
  have hcoeff : (MvPolynomial.eval (groupedCubeSource blockStart hm hfirst q)).comp
      MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  rw [hcoeff] at h
  simpa only [Function.comp_def, map_zero] using h

/-- Every grouped-star IPS certificate has joint degree at least the
number of blocks. The separate non-unit strengthening remains necessary
for the full exact classification. -/
theorem ipsDegreeAtLeast_blockCount (m : ℕ) (blockStart : Fin m → Bool)
    (hshape : BlockShape m blockStart) :
    IPSDegreeAtLeast m blockStart (blockCount m blockStart) := by
  rcases hshape with ⟨hm, hfirst⟩
  have hmem : (⟨0, hm⟩ : Fin m) ∈ blockStarts m blockStart := by
    simp [blockStarts, hfirst]
  have hk : 1 ≤ blockCount m blockStart := by
    exact Finset.one_le_card.mpr ⟨⟨0, hm⟩, hmem⟩
  intro C hC
  by_contra hdegree
  let H := MvPolynomial.aeval (groupedCubeFormalSubstitution blockStart hm hfirst) C
  have hH : H.totalDegree < blockCount m blockStart := by
    dsimp [H]
    have hle := groupedCube_aeval_degree_le
      (groupedCubeFormalSubstitution blockStart hm hfirst)
      (groupedCubeFormalSubstitution_degree blockStart hm hfirst) C
    omega
  have hzero := cube_sum_zero_of_totalDegree_lt H hH
  have hsum :
      (∑ q : Fin (blockCount m blockStart) → F2,
        MvPolynomial.eval₂ (RingHom.id F2) q H) =
        ∑ q : Fin (blockCount m blockStart) → F2,
          if ∀ b, q b = 1 then (0 : F2) else 1 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hall : ∀ b, q b = 1
    · simp only [if_pos hall]
      exact groupedCube_restriction_eval_one blockStart hm hfirst C hC q hall
    · obtain ⟨b, hb⟩ := not_forall.mp hall
      have hbzero : q b = 0 := by
        have hbinary : ∀ z : F2, z = 0 ∨ z = 1 := by
          intro z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hbinary (q b) with hz | ho
        · exact hz
        · exact False.elim (hb ho)
      simp only [if_neg hall]
      exact groupedCube_restriction_eval_nonone blockStart hm hfirst C hC q b hbzero
  have hone := cube_sum_except_one (blockCount m blockStart) hk
  rw [hsum, hone] at hzero
  exact one_ne_zero hzero

end

end P06GroupedStar

-- Source module: GroupedUpper
namespace P06GroupedStar
noncomputable section

open MvPolynomial

/-- The prescribed grouped fallback has one factor for every block end,
plus the shared x-variable. -/
theorem groupedFallback_degree_le (m : ℕ) (blockStart : Fin m → Bool) :
    (groupedFallback m blockStart).totalDegree ≤
      (blockEnds m blockStart).card + 1 := by
  let S := blockEnds m blockStart
  have hprod : (∏ i ∈ S, blockTailPolynomial m i).totalDegree ≤
      ∑ i ∈ S, (blockTailPolynomial m i).totalDegree := by
    exact totalDegree_finsetProd S (fun i => blockTailPolynomial m i)
  calc
    _ ≤ (X (xVar m)).totalDegree +
        (∏ i ∈ S, blockTailPolynomial m i).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + ∑ i ∈ S, (blockTailPolynomial m i).totalDegree := by
      exact Nat.add_le_add (by simp [X]) hprod
    _ = S.card + 1 := by
      simp [S, X, blockTailPolynomial, Nat.add_comm]
theorem blockCount_eq_m_of_allBlocksAreUnits (m : ℕ)
    (blockStart : Fin m → Bool)
    (hunit : AllBlocksAreUnits m blockStart) :
    blockCount m blockStart = m := by
  have hstarts : blockStarts m blockStart = Finset.univ := by
    ext i
    simp [blockStarts, hunit i]
  simp [blockCount, hstarts]

theorem groupedFallback_degree_le_blockCount (m : ℕ)
    (blockStart : Fin m → Bool) (hshape : BlockShape m blockStart) :
    (groupedFallback m blockStart).totalDegree ≤
      blockCount m blockStart + 1 := by
  rcases hshape with ⟨hm, hfirst⟩
  calc
    _ ≤ (blockEnds m blockStart).card + 1 :=
      groupedFallback_degree_le m blockStart
    _ = blockCount m blockStart + 1 := by
      rw [blockCount, blockEnds_card_eq_starts blockStart hm hfirst]


/-- The global fallback uses one linear factor per position, together with x. -/
theorem globalFallback_degree_le (m : ℕ) :
    (globalFallback m).totalDegree ≤ m + 1 := by
  unfold globalFallback
  calc
    _ ≤ (X (xVar m)).totalDegree +
        (∏ i : Fin m, (1 + X (yVar m i))).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + ∑ i : Fin m, (1 + X (yVar m i)).totalDegree := by
      exact Nat.add_le_add (by simp [X])
        (totalDegree_finsetProd Finset.univ (fun i : Fin m => 1 + X (yVar m i)))
    _ ≤ 1 + ∑ _i : Fin m, 1 := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      calc
        (1 + X (yVar m i)).totalDegree ≤ max 0 (X (yVar m i)).totalDegree := by
          simpa using (totalDegree_add (1 : Poly (2 * m + 1))
            (X (yVar m i)))
        _ = 1 := by simp [X]
    _ = m + 1 := by simp [Nat.add_comm]

/-- Shared-prefix circuit for the unit/global-fallback/branch certificate. -/
def unitUpperGates {ι : Type*} (u g : ι) (y branch : ℕ → ι) :
    ℕ → List (Gate ι)
  | 0 => [.input u, .input g, .add 0 1, .constant 1]
  | t + 1 => unitUpperGates u g y branch t ++
      [.input (y t), .input (branch t),
       .mul (6*t+3) (6*t+5), .mul (6*t+3) (6*t+4),
       .add (6*t+2) (6*t+6), .add (6*t+3) (6*t+7)]

theorem unitUpperGates_length {ι : Type*} (u g : ι) (y branch : ℕ → ι)
    (t : ℕ) : (unitUpperGates u g y branch t).length = 6*t+4 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [unitUpperGates, ih]; omega

theorem unitUpperGates_referencesEarlier {ι : Type*}
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) :
    ∀ pos, ∀ hpos : pos < (unitUpperGates u g y branch t).length,
      match (unitUpperGates u g y branch t)[pos]? with
      | some (.add a b) => a < pos ∧ b < pos
      | some (.mul a b) => a < pos ∧ b < pos
      | _ => True := by
  induction t with
  | zero =>
      intro pos hpos
      have hp : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by
        simp [unitUpperGates] at hpos
        omega
      rcases hp with hp | hp | hp | hp <;> subst pos <;>
        simp [unitUpperGates]
  | succ t ih =>
      intro pos hpos
      by_cases h : pos < (unitUpperGates u g y branch t).length
      · rw [unitUpperGates, List.getElem?_append_left h]
        exact ih pos h
      · rw [unitUpperGates, List.getElem?_append_right (Nat.le_of_not_gt h)]
        have hlen := unitUpperGates_length u g y branch t
        simp only [hlen] at h hpos ⊢
        have hpos' : pos < 6*t+10 := by
          simpa [unitUpperGates, hlen] using hpos
        have hp : pos = 6*t+4 ∨ pos = 6*t+5 ∨ pos = 6*t+6 ∨
            pos = 6*t+7 ∨ pos = 6*t+8 ∨ pos = 6*t+9 := by omega
        rcases hp with hp | hp | hp | hp | hp | hp <;> subst pos <;>
          simp [Gate.add, Gate.mul] <;> omega

theorem foldGateValues_length {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (gates : List (Gate ι)) (values : List R) :
    (gates.foldl (fun xs gate => xs ++ [evalGate input xs gate]) values).length =
      values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp
  | cons gate gates ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp
      omega

def unitUpperValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) (input : ι → R) : List R :=
  (unitUpperGates u g y branch t).foldl
    (fun xs gate => xs ++ [evalGate input xs gate]) []

theorem unitUpperValues_length {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) (input : ι → R) :
    (unitUpperValues u g y branch t input).length = 6*t+4 := by
  rw [unitUpperValues, foldGateValues_length, unitUpperGates_length]
  simp

theorem unitUpperValues_succ {ι R : Type*} [CommSemiring R]
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) (input : ι → R) :
    unitUpperValues u g y branch (t+1) input =
      let xs := unitUpperValues u g y branch t input
      let prod := xs.getD (6*t+3) 0
      let sum := xs.getD (6*t+2) 0
      xs ++ [input (y t), input (branch t),
        prod * input (branch t),
        prod * input (y t),
        sum + prod * input (branch t),
        prod + prod * input (y t)] := by
  set xs := unitUpperValues u g y branch t input with hxs
  have hlen : xs.length = 6*t+4 := by rw [hxs, unitUpperValues_length]
  have holdprod (ys : List R) :
      (xs ++ ys).getD (6*t+3) 0 = xs.getD (6*t+3) 0 := by
    apply List.getD_append
    omega
  have holdsum (ys : List R) :
      (xs ++ ys).getD (6*t+2) 0 = xs.getD (6*t+2) 0 := by
    apply List.getD_append
    omega
  have htail (a : R) (ys : List R) :
      (xs ++ (a :: ys)).getD (6*t+4) 0 = a := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  have hbranch (a b : R) (ys : List R) :
      (xs ++ (a :: b :: ys)).getD (6*t+5) 0 = b := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  have hplusstage (a b c : R) (ys : List R) :
      (xs ++ (a :: b :: c :: ys)).getD (6*t+6) 0 = c := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  have hprodY (a b c d : R) (ys : List R) :
      (xs ++ (a :: b :: c :: d :: ys)).getD (6*t+7) 0 = d := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  change (unitUpperGates u g y branch (t+1)).foldl
      (fun xs gate => xs ++ [evalGate input xs gate]) [] = _
  rw [unitUpperGates, List.foldl_append]
  change ([Gate.input (y t), Gate.input (branch t),
      Gate.mul (6*t+3) (6*t+5), Gate.mul (6*t+3) (6*t+4),
      Gate.add (6*t+2) (6*t+6), Gate.add (6*t+3) (6*t+7)].foldl
        (fun xs gate => xs ++ [evalGate input xs gate]) xs) = _
  simp only [List.foldl_cons, List.foldl_nil, evalGate, List.append_assoc,
    List.cons_append, List.nil_append, holdprod, holdsum, htail, hbranch,
    hplusstage, hprodY]

theorem unitUpperValues_registers {ι R : Type*} [CommSemiring R]
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) (input : ι → R) :
    (unitUpperValues u g y branch t input).getD (6*t+3) 0 =
      ∏ i ∈ Finset.range t, (input (y i) + 1) ∧
    (unitUpperValues u g y branch t input).getD (6*t+2) 0 =
      input u + input g + ∑ j ∈ Finset.range t,
        (∏ i ∈ Finset.range j, (input (y i) + 1)) *
          input (branch j) := by
  induction t with
  | zero => simp [unitUpperValues, unitUpperGates, evalGate]
  | succ t ih =>
      constructor
      · rw [unitUpperValues_succ]
        rw [List.getD_append_right _ _ _ _ (by
          rw [unitUpperValues_length]
          omega)]
        have hindex : 6*(t+1)+3-(6*t+4) = 5 := by omega
        simp only [unitUpperValues_length, hindex]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [ih.1, Finset.prod_range_succ]
        ring
      · rw [unitUpperValues_succ]
        rw [List.getD_append_right _ _ _ _ (by
          rw [unitUpperValues_length]
          omega)]
        have hindex : 6*(t+1)+2-(6*t+4) = 4 := by omega
        simp only [unitUpperValues_length, hindex]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [ih.1, ih.2, Finset.sum_range_succ]
        simp only [add_assoc]

def unitUpperCircuit {ι : Type*} (u g : ι) (y branch : ℕ → ι)
    (t : ℕ) : ArithmeticCircuit ι where
  gates := unitUpperGates u g y branch t
  output := 6*t+2
  output_lt := by rw [unitUpperGates_length]; omega
  referencesEarlier := unitUpperGates_referencesEarlier u g y branch t

theorem unitUpperCircuit_eval {ι R : Type*} [CommSemiring R]
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) (input : ι → R) :
    evalCircuit (unitUpperCircuit u g y branch t) input =
      input u + input g + ∑ j ∈ Finset.range t,
        (∏ i ∈ Finset.range j, (input (y i) + 1)) *
          input (branch j) := by
  exact (unitUpperValues_registers u g y branch t input).2
attribute [irreducible] unitUpperCircuit

theorem unitUpperCircuit_size {ι : Type*}
    (u g : ι) (y branch : ℕ → ι) (t : ℕ) :
    circuitSize (unitUpperCircuit u g y branch t) ≤ 6*(t+1) := by
  simp [circuitSize, unitUpperCircuit, unitUpperGates_length]
  omega

def unitUpperBranchPrefix (m : ℕ) (blockStart : Fin m → Bool) :
    List (Poly (2*m+1)) :=
  (Finset.univ.toList.map (boolAxiom (n := 2*m+1))) ++
    [1 + X (xVar m)] ++
    (Finset.univ.toList.map fun i : Fin m =>
      X (xVar m) * X (yVar m i))

def unitUpperBeforeFallback (m : ℕ) (blockStart : Fin m → Bool) :
    List (Poly (2*m+1)) :=
  unitUpperBranchPrefix m blockStart ++
    (Finset.univ.toList.flatMap (prefixBad m blockStart))

def unitUpperUnitInput (m : ℕ) (blockStart : Fin m → Bool) :
    jointVariables m blockStart :=
  Sum.inr ⟨2*m+1, by
    simp [jointVariables, originalGenerators]
  ⟩

def unitUpperBranchInput (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : jointVariables m blockStart :=
  let j := (Finset.univ.toList).idxOf i
  Sum.inr ⟨2*m+2+j, by
    have hmem : i ∈ Finset.univ.toList :=
      Finset.mem_toList.mpr (Finset.mem_univ i)
    have hj := List.idxOf_lt_length_iff.mpr hmem
    have hlen : (Finset.univ.toList : List (Fin m)).length = m := by simp
    have htotal : 2*m+2+m ≤ (originalGenerators m blockStart).length := by
      simp [originalGenerators, List.length_append, List.length_map]
      omega
    omega
  ⟩

def unitUpperFallbackInput (m : ℕ) (blockStart : Fin m → Bool) :
    jointVariables m blockStart :=
  Sum.inr ⟨(originalGenerators m blockStart).length - 2, by
    have hlen : 2 ≤ (originalGenerators m blockStart).length := by
      simp [originalGenerators, List.length_append]
      omega
    omega
  ⟩

def unitUpperYInput (m : ℕ) (blockStart : Fin m → Bool) :
    ℕ → jointVariables m blockStart :=
  fun n => if h : n < m then Sum.inl (yVar m ⟨n, h⟩)
    else Sum.inl (xVar m)

def unitUpperBranchInputNat (m : ℕ) (blockStart : Fin m → Bool) :
    ℕ → jointVariables m blockStart :=
  fun n => if h : n < m then unitUpperBranchInput m blockStart ⟨n, h⟩
    else unitUpperUnitInput m blockStart

theorem unitUpperUnitInput_substitute (m : ℕ) (blockStart : Fin m → Bool) :
    substituteGenerators m blockStart (unitUpperUnitInput m blockStart) =
      1 + X (xVar m) := by
  simp [substituteGenerators, unitUpperUnitInput, originalGenerators]

theorem unitUpperBranchInput_substitute (m : ℕ)
    (blockStart : Fin m → Bool) (i : Fin m) :
    substituteGenerators m blockStart (unitUpperBranchInput m blockStart i) =
      X (xVar m) * X (yVar m i) := by
  have hmem : i ∈ Finset.univ.toList :=
    Finset.mem_toList.mpr (Finset.mem_univ i)
  have hj := List.idxOf_lt_length_iff.mpr hmem
  have hmap :
      (Finset.univ.toList.map (fun j : Fin m =>
        X (xVar m) * X (yVar m j))).getD
          ((Finset.univ.toList).idxOf i) 0 =
        X (xVar m) * X (yVar m i) := by
    have hmaplen :
        (Finset.univ.toList).idxOf i <
          (Finset.univ.toList.map (fun j : Fin m =>
            X (xVar m) * X (yVar m j))).length := by
      simpa [List.length_map] using hj
    rw [List.getD_eq_getElem
      (l := Finset.univ.toList.map (fun j : Fin m =>
        X (xVar m) * X (yVar m j))) (d := 0) hmaplen,
      List.getElem_map, List.getElem_idxOf hj]
  let A := Finset.univ.toList.map (boolAxiom (n := 2*m+1))
  let B := Finset.univ.toList.map (fun j : Fin m =>
    X (xVar m) * X (yVar m j))
  let T := Finset.univ.toList.flatMap (prefixBad m blockStart)
  have hA : A.length = 2*m+1 := by simp [A]
  have hB : B.length = m := by simp [B]
  have hlist : originalGenerators m blockStart =
      A ++ ([1 + X (xVar m)] ++ (B ++ (T ++
        [globalFallback m, groupedFallback m blockStart]))) := by
    simp [A, B, T, originalGenerators, List.append_assoc]
  change (originalGenerators m blockStart).getD
      (2*m+2+(Finset.univ.toList).idxOf i) 0 =
    X (xVar m) * X (yVar m i)
  rw [hlist]
  rw [List.getD_append_right _ _ _ _
    (by rw [hA]; omega)]
  have hindex1 :
      2*m+2+(Finset.univ.toList).idxOf i - A.length =
        1+(Finset.univ.toList).idxOf i := by rw [hA]; omega
  rw [hindex1]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_singleton]
  have hindex2 :
      1+(Finset.univ.toList).idxOf i - 1 =
        (Finset.univ.toList).idxOf i := by omega
  rw [hindex2]
  have hBidx : (Finset.univ.toList).idxOf i < B.length := by
    simpa [B] using hj
  rw [List.getD_append B (T ++
    [globalFallback m, groupedFallback m blockStart]) 0 _ hBidx]
  exact hmap

theorem unitUpperFallbackInput_substitute (m : ℕ)
    (blockStart : Fin m → Bool) :
    substituteGenerators m blockStart (unitUpperFallbackInput m blockStart) =
      globalFallback m := by
  have hlist : originalGenerators m blockStart =
      unitUpperBeforeFallback m blockStart ++
        [globalFallback m, groupedFallback m blockStart] := by
    rfl
  simp only [substituteGenerators, unitUpperFallbackInput]
  rw [hlist]
  have hindex : (unitUpperBeforeFallback m blockStart ++
      [globalFallback m, groupedFallback m blockStart]).length - 2 =
        (unitUpperBeforeFallback m blockStart).length := by simp
  rw [hindex]
  rw [List.getD_append_right _ _ _ _
    (Nat.le_refl (unitUpperBeforeFallback m blockStart).length)]
  simp

abbrev allUnitUpperCircuit (m : ℕ) (blockStart : Fin m → Bool) :
    certificateCircuit m blockStart :=
  unitUpperCircuit (unitUpperUnitInput m blockStart)
    (unitUpperFallbackInput m blockStart)
    (unitUpperYInput m blockStart)
    (unitUpperBranchInputNat m blockStart) m

def allUnitUpperCertificate (m : ℕ) (blockStart : Fin m → Bool) :
    JointPoly m blockStart :=
  evalCircuit (unitUpperCircuit (unitUpperUnitInput m blockStart)
    (unitUpperFallbackInput m blockStart)
    (unitUpperYInput m blockStart)
    (unitUpperBranchInputNat m blockStart) m)
    (fun i => (MvPolynomial.X i : JointPoly m blockStart))

theorem allUnitUpperCircuit_size (m : ℕ) (blockStart : Fin m → Bool) :
    circuitSize (allUnitUpperCircuit m blockStart) ≤ 6*(m+1) := by
  exact unitUpperCircuit_size _ _ _ _ m

set_option maxHeartbeats 800000 in

theorem allUnitUpperCircuit_formula (m : ℕ) (blockStart : Fin m → Bool) :
    evalCircuit (unitUpperCircuit (unitUpperUnitInput m blockStart)
      (unitUpperFallbackInput m blockStart)
      (unitUpperYInput m blockStart)
      (unitUpperBranchInputNat m blockStart) m)
      (fun i => (MvPolynomial.X i : JointPoly m blockStart)) =
        MvPolynomial.X (unitUpperUnitInput m blockStart) +
        MvPolynomial.X (unitUpperFallbackInput m blockStart) +
        ∑ j ∈ Finset.range m,
          (∏ i ∈ Finset.range j,
            (1 + MvPolynomial.X (unitUpperYInput m blockStart i))) *
          MvPolynomial.X (unitUpperBranchInputNat m blockStart j) := by
  simpa only [add_comm] using
    (unitUpperCircuit_eval (unitUpperUnitInput m blockStart)
      (unitUpperFallbackInput m blockStart)
      (unitUpperYInput m blockStart)
      (unitUpperBranchInputNat m blockStart) m
      (fun i => (MvPolynomial.X i : JointPoly m blockStart)))

theorem allUnitUpperCertificate_formula (m : ℕ)
    (blockStart : Fin m → Bool) :
    allUnitUpperCertificate m blockStart =
        MvPolynomial.X (unitUpperUnitInput m blockStart) +
        MvPolynomial.X (unitUpperFallbackInput m blockStart) +
        ∑ j ∈ Finset.range m,
          (∏ i ∈ Finset.range j,
            (1 + MvPolynomial.X (unitUpperYInput m blockStart i))) *
          MvPolynomial.X (unitUpperBranchInputNat m blockStart j) := by
  exact allUnitUpperCircuit_formula m blockStart


theorem unitProductTelescope {n : ℕ} (q : ℕ → Poly n) (k : ℕ) :
    1 + ∏ i ∈ Finset.range k, q i =
      ∑ j ∈ Finset.range k,
        (∏ i ∈ Finset.range j, q i) * (1 + q j) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self,
      MvPolynomial.C_0]
  induction k with
  | zero => simp; ring_nf; exact h2
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      rw [← ih]
      ring_nf
      rw [h2]
      simp

def unitUpperFactor (m : ℕ) (i : ℕ) : Poly (2*m+1) :=
  if h : i < m then 1 + X (yVar m ⟨i, h⟩) else 1
theorem unitUpperProductTelescope (m : ℕ) :
    1 + ∏ i ∈ Finset.range m, unitUpperFactor m i =
      ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j, unitUpperFactor m i) *
          (1 + unitUpperFactor m j) := by
  exact unitProductTelescope (unitUpperFactor m) m

theorem unitUpperFactor_prod (m : ℕ) :
    ∏ i ∈ Finset.range m, unitUpperFactor m i =
      ∏ i : Fin m, (1 + X (yVar m i)) := by
  rw [← Fin.prod_univ_eq_prod_range (unitUpperFactor m) m]
  apply Finset.prod_congr rfl
  intro i hi
  simp [unitUpperFactor, i.isLt]

theorem unitUpperYInput_actual (m : ℕ) (blockStart : Fin m → Bool)
    (i : ℕ) (hi : i < m) :
    substituteGenerators m blockStart (unitUpperYInput m blockStart i) =
      X (yVar m ⟨i, hi⟩) := by
  simp [unitUpperYInput, hi, substituteGenerators]

theorem unitUpperBranchInputNat_actual (m : ℕ)
    (blockStart : Fin m → Bool) (i : ℕ) (hi : i < m) :
    substituteGenerators m blockStart
      (unitUpperBranchInputNat m blockStart i) =
        X (xVar m) * X (yVar m ⟨i, hi⟩) := by
  simp [unitUpperBranchInputNat, hi, unitUpperBranchInput_substitute]

def unitUpperYPoly (m : ℕ) (i : ℕ) : Poly (2*m+1) :=
  if h : i < m then X (yVar m ⟨i, h⟩) else 0

theorem allUnitUpperCertificate_zero (m : ℕ)
    (blockStart : Fin m → Bool) :
    MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (allUnitUpperCertificate m blockStart) = 0 := by
  rw [allUnitUpperCertificate_formula]
  simp only [map_add, map_sum, map_mul, map_prod, MvPolynomial.aeval_X]
  simp [zeroPlaceholders, unitUpperUnitInput, unitUpperFallbackInput]
  apply Finset.sum_eq_zero
  intro j hj
  have hjm : j < m := Finset.mem_range.mp hj
  simp [zeroPlaceholders, unitUpperBranchInputNat, hjm, unitUpperBranchInput]

theorem allUnitUpperCertificate_actual (m : ℕ)
    (blockStart : Fin m → Bool) :
    MvPolynomial.aeval (substituteGenerators m blockStart)
      (allUnitUpperCertificate m blockStart) = 1 := by
  rw [allUnitUpperCertificate_formula]
  simp only [map_add, map_sum, map_mul, map_prod, map_one,
    MvPolynomial.aeval_X]
  simp only [unitUpperUnitInput_substitute,
    unitUpperFallbackInput_substitute]
  have hterms :
      ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j,
          (1 + substituteGenerators m blockStart
            (unitUpperYInput m blockStart i))) *
          substituteGenerators m blockStart
            (unitUpperBranchInputNat m blockStart j) =
      ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j, unitUpperFactor m i) *
          (X (xVar m) * unitUpperYPoly m j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hpref :
        ∏ i ∈ Finset.range j,
          (1 + substituteGenerators m blockStart
            (unitUpperYInput m blockStart i)) =
        ∏ i ∈ Finset.range j, unitUpperFactor m i := by
      apply Finset.prod_congr rfl
      intro i hi
      have him : i < m := (Finset.mem_range.mp hi).trans hjm
      rw [unitUpperYInput_actual m blockStart i him]
      simp [unitUpperFactor, him]
    rw [hpref, unitUpperBranchInputNat_actual m blockStart j hjm]
    simp [unitUpperYPoly, hjm]
  rw [hterms]
  have h2 : (2 : Poly (2*m+1)) = 0 := by
    change ((2 : ℕ) : Poly (2*m+1)) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self,
      MvPolynomial.C_0]
  have htel :
      ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j, unitUpperFactor m i) *
          unitUpperYPoly m j =
      1 + ∏ i ∈ Finset.range m, unitUpperFactor m i := by
    rw [unitUpperProductTelescope]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    simp only [unitUpperFactor, unitUpperYPoly, dif_pos hjm]
    ring_nf
    rw [h2]
    simp
  have hglobal :
      globalFallback m =
        X (xVar m) * ∏ i ∈ Finset.range m, unitUpperFactor m i := by
    unfold globalFallback
    rw [← unitUpperFactor_prod]
  have hfactor :
      ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j, unitUpperFactor m i) *
          (X (xVar m) * unitUpperYPoly m j) =
        X (xVar m) *
          ∑ j ∈ Finset.range m,
            (∏ i ∈ Finset.range j, unitUpperFactor m i) *
              unitUpperYPoly m j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hglobal, hfactor, htel]
  have hx2 : X (xVar m) + X (xVar m) = 0 := by
    have h2' : (2 : Poly (2*m+1)) = 0 := h2
    calc
      _ = (2 : Poly (2*m+1)) * X (xVar m) := by ring
      _ = 0 := by rw [h2']; simp
  ring_nf
  rw [h2]
  simp
end

theorem allUnitUpperCertificate_degree (m : ℕ)
    (blockStart : Fin m → Bool) (hshape : BlockShape m blockStart)
    (hunit : AllBlocksAreUnits m blockStart) :
    (allUnitUpperCertificate m blockStart).totalDegree ≤
      blockCount m blockStart := by
  rcases hshape with ⟨hm, hfirst⟩
  have hcount : blockCount m blockStart = m :=
    blockCount_eq_m_of_allBlocksAreUnits m blockStart hunit
  rw [allUnitUpperCertificate_formula]
  have hfactor (i : ℕ) (hi : i < m) :
      ((1 : JointPoly m blockStart) +
        MvPolynomial.X (unitUpperYInput m blockStart i)).totalDegree ≤ 1 := by
    have hvar :
        ((MvPolynomial.X (unitUpperYInput m blockStart i) :
          JointPoly m blockStart)).totalDegree = 1 := by
      exact MvPolynomial.totalDegree_X (R := F2)
        (unitUpperYInput m blockStart i)
    simpa [hvar] using
      (MvPolynomial.totalDegree_add (1 : JointPoly m blockStart)
        (MvPolynomial.X (unitUpperYInput m blockStart i) :
          JointPoly m blockStart))
  have hpref (j : ℕ) (hj : j ≤ m) :
      (∏ i ∈ Finset.range j,
        ((1 : JointPoly m blockStart) +
          (MvPolynomial.X (unitUpperYInput m blockStart i) :
            JointPoly m blockStart))).totalDegree ≤ j := by
    calc
      _ ≤ ∑ i ∈ Finset.range j,
          ((1 : JointPoly m blockStart) +
            (MvPolynomial.X (unitUpperYInput m blockStart i) :
              JointPoly m blockStart)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i ∈ Finset.range j, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        exact hfactor i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
      _ = j := by simp
  have hterm (j : ℕ) (hj : j < m) :
      ((∏ i ∈ Finset.range j,
          ((1 : JointPoly m blockStart) +
            (MvPolynomial.X (unitUpperYInput m blockStart i) :
              JointPoly m blockStart))) *
        (MvPolynomial.X (unitUpperBranchInputNat m blockStart j) :
          JointPoly m blockStart)).totalDegree ≤ m := by
    calc
      _ ≤ (∏ i ∈ Finset.range j,
            ((1 : JointPoly m blockStart) +
              (MvPolynomial.X (unitUpperYInput m blockStart i) :
                JointPoly m blockStart))).totalDegree +
          (MvPolynomial.X (unitUpperBranchInputNat m blockStart j) :
            JointPoly m blockStart).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ j + 1 := Nat.add_le_add (hpref j (Nat.le_of_lt hj)) (by simp)
      _ ≤ m := Nat.succ_le_of_lt hj
  have hsum :
      (∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j,
          ((1 : JointPoly m blockStart) +
            (MvPolynomial.X (unitUpperYInput m blockStart i) :
              JointPoly m blockStart))) *
        (MvPolynomial.X (unitUpperBranchInputNat m blockStart j) :
          JointPoly m blockStart)).totalDegree ≤ m := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    exact hterm j (Finset.mem_range.mp hj)
  have hmpos : 0 < m := hm
  calc
    _ ≤ max (max 1 1) m := by
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le_max ((MvPolynomial.totalDegree_add _ _).trans (by simp)) hsum)
    _ = m := by simp [Nat.max_eq_right (by omega : 1 ≤ m)]
    _ = blockCount m blockStart := hcount.symm

theorem allUnitUpperCircuit_isIPSCertificate (m : ℕ)
    (blockStart : Fin m → Bool) :
    circuitIsIPSCertificate m blockStart
      (allUnitUpperCircuit m blockStart) := by
  constructor
  · change MvPolynomial.aeval (zeroPlaceholders m blockStart)
        (allUnitUpperCertificate m blockStart) = 0
    exact allUnitUpperCertificate_zero m blockStart
  · change MvPolynomial.aeval (substituteGenerators m blockStart)
        (allUnitUpperCertificate m blockStart) = 1
    exact allUnitUpperCertificate_actual m blockStart
theorem allUnits_upper_interface (m : ℕ) (blockStart : Fin m → Bool)
    (hshape : BlockShape m blockStart)
    (hunit : AllBlocksAreUnits m blockStart) :
    IPSDegreeAtMost m blockStart (blockCount m blockStart) ∧
      ∃ C₀ : certificateCircuit m blockStart,
        circuitIsIPSCertificate m blockStart C₀ ∧
        (evalCircuit C₀
          (fun i => (MvPolynomial.X i : JointPoly m blockStart))).totalDegree ≤
            blockCount m blockStart ∧
        circuitSize C₀ ≤ 6 * (m + 1) := by
  refine ⟨?_, allUnitUpperCircuit m blockStart, ?_⟩
  · refine ⟨allUnitUpperCertificate m blockStart, ?_⟩
    refine ⟨?_, allUnitUpperCertificate_degree m blockStart hshape hunit⟩
    exact ⟨allUnitUpperCertificate_zero m blockStart,
      allUnitUpperCertificate_actual m blockStart⟩
  · refine ⟨allUnitUpperCircuit_isIPSCertificate m blockStart, ?_, ?_⟩
    · simpa [allUnitUpperCertificate] using
        allUnitUpperCertificate_degree m blockStart hshape hunit
    · exact allUnitUpperCircuit_size m blockStart

noncomputable def groupedGeneratorInput (m : ℕ) (blockStart : Fin m → Bool)
    (p : Poly (2*m+1)) (hp : p ∈ originalGenerators m blockStart) :
    jointVariables m blockStart :=
  Sum.inr (Classical.choose (generator_has_placeholder m blockStart p hp))

theorem groupedGeneratorInput_placeholder (m : ℕ)
    (blockStart : Fin m → Bool) (p : Poly (2*m+1))
    (hp : p ∈ originalGenerators m blockStart) :
    (MvPolynomial.X (groupedGeneratorInput m blockStart p hp) :
      JointPoly m blockStart) =
        generatorPlaceholder m blockStart p hp := rfl
noncomputable def groupedBranchPlaceholder (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : jointVariables m blockStart :=
  groupedGeneratorInput m blockStart
    (X (xVar m) * X (yVar m i))
    (branch_mem_generators m blockStart i)

noncomputable def groupedPrefixDefectGates (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : List (Gate (jointVariables m blockStart)) :=
  if h : i.val = 0 ∨ blockStart i = true then
    let a := (1 + X (yVar m i)) * (1 + X (pVar m i))
    let b := X (yVar m i) * X (pVar m i)
    let hc := firstPrefixClauses_present m blockStart i h
    let ha := prefixClause_mem_generators m blockStart i a hc.1
    let hb := prefixClause_mem_generators m blockStart i b hc.2
    [.input (groupedGeneratorInput m blockStart a ha),
     .input (groupedGeneratorInput m blockStart b hb),
     .constant 0, .constant 0]
  else
    let prev := X (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)
    let y := X (yVar m i)
    let p := X (pVar m i)
    let a := (1 + prev) * (1 + y) * p
    let b := (1 + prev) * y * p
    let c := prev * (1 + y) * (1 + p)
    let d := prev * y * p
    let hc := laterPrefixClauses_present m blockStart i h
    let ha := prefixClause_mem_generators m blockStart i a hc.1
    let hb := prefixClause_mem_generators m blockStart i b hc.2.1
    let hcc := prefixClause_mem_generators m blockStart i c hc.2.2.1
    let hd := prefixClause_mem_generators m blockStart i d hc.2.2.2
    [.input (groupedGeneratorInput m blockStart a ha),
     .input (groupedGeneratorInput m blockStart b hb),
     .input (groupedGeneratorInput m blockStart c hcc),
     .input (groupedGeneratorInput m blockStart d hd)]

noncomputable def groupedUpperStage (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : List (Gate (jointVariables m blockStart)) :=
  let base := 4 + 19 * i.val
  let starts := i.val = 0 ∨ blockStart i = true
  let ends := i ∈ blockEnds m blockStart
  let prevP := if starts then base + 8 else base - 6
  let prevT := if i.val = 0 then 3 else base - 1
  [.input (Sum.inl (xVar m)),
   if starts then .constant 1 else
     .input (Sum.inl (pVar m ⟨i.val - 1, by have := i.isLt; omega⟩)),
   .input (groupedBranchPlaceholder m blockStart i)] ++
   groupedPrefixDefectGates m blockStart i ++
   [.add (base+3) (base+4),
    .add (base+5) (base+6),
    .add (base+7) (base+8),
    .mul base (base+9),
    .mul (base+1) (base+2),
    .add prevP (base+11),
    .add (base+12) (base+10),
    .input (Sum.inl (pVar m i)),
    .mul (base+14) prevT,
    .add (base+13) (base+15),
    .constant 0,
    if ends then .add (base+16) (base+17)
      else .add prevT (base+17)]

theorem groupedUpperStage_length (m : ℕ) (blockStart : Fin m → Bool)
    (i : Fin m) : (groupedUpperStage m blockStart i).length = 19 := by
  simp [groupedUpperStage, groupedPrefixDefectGates, List.length_append]
  split <;> simp
noncomputable def groupedUpperStageList (m : ℕ) (blockStart : Fin m → Bool) :
    List (Gate (jointVariables m blockStart)) :=
  (List.finRange m).flatMap (groupedUpperStage m blockStart)

theorem groupedUpperStageList_length (m : ℕ) (blockStart : Fin m → Bool) :
    (groupedUpperStageList m blockStart).length = 19*m := by
  rw [groupedUpperStageList, List.length_flatMap]
  simp [groupedUpperStage_length]
  omega
set_option maxHeartbeats 1000000 in
theorem groupedUpperStage_referencesEarlier (m : ℕ)
    (blockStart : Fin m → Bool) (i : Fin m) :
    ∀ pos, ∀ hpos : pos < (groupedUpperStage m blockStart i).length,
      match (groupedUpperStage m blockStart i)[pos]? with
      | some (.add a b) => a < 4 + 19*i.val + pos ∧
          b < 4 + 19*i.val + pos
      | some (.mul a b) => a < 4 + 19*i.val + pos ∧
          b < 4 + 19*i.val + pos
      | _ => True := by
  intro pos hpos
  rw [groupedUpperStage_length] at hpos
  interval_cases pos <;>
    simp [groupedUpperStage, groupedPrefixDefectGates] <;>
    split_ifs <;> simp_all <;> omega
end P06GroupedStar

-- Source module: GroupedUnitCase
namespace P06GroupedStar

/-- For unit-sized blocks, the exact joint degree and a linear-size attaining
circuit are established together. This does not claim the non-unit case. -/
theorem groupedStar_unitBlocks_exact (m : ℕ) (blockStart : Fin m → Bool)
    (hshape : BlockShape m blockStart) (hunit : AllBlocksAreUnits m blockStart) :
    IPSDegreeAtMost m blockStart (classifiedDegree m blockStart) ∧
    IPSDegreeAtLeast m blockStart (classifiedDegree m blockStart) ∧
    ∃ C₀ : certificateCircuit m blockStart,
      circuitIsIPSCertificate m blockStart C₀ ∧
      (evalCircuit C₀
        (fun i => (MvPolynomial.X i : JointPoly m blockStart))).totalDegree ≤
          classifiedDegree m blockStart ∧
      circuitSize C₀ ≤ 6 * (m + blockCount m blockStart + 1) := by
  have hd : classifiedDegree m blockStart = blockCount m blockStart := by
    simp [classifiedDegree, hunit]
  rw [hd]
  obtain ⟨hu, C₀, hc, hd, hs⟩ := allUnits_upper_interface m blockStart hshape hunit
  refine ⟨hu, ipsDegreeAtLeast_blockCount m blockStart hshape, C₀, hc, hd, ?_⟩
  omega

end P06GroupedStar

-- Source module: GroupedFormula
noncomputable section
open Classical MvPolynomial
namespace P06GroupedStar.FM

inductive E (ι : Type*) where
  | var (v : ι) | zero | add (p q : E ι) | mul (p q : E ι)
namespace E
variable {ι : Type*}
def val : E ι → MvPolynomial ι F2 | .var v=>MvPolynomial.X v | .zero=>0 | .add p q=>p.val+q.val | .mul p q=>p.val*q.val
def size : E ι → ℕ | .var _ | .zero=>1 | .add p q | .mul p q=>p.size+q.size+1

private def ok (k : ℕ) : Gate ι→Prop | .add i j | .mul i j => i<k ∧ j<k | _=>True
private structure Tape (ι : Type*) where
  gates : List (Gate ι)
  good : ∀ i (_ : i < gates.length), match gates[i]? with | some (.add a b) | some (.mul a b) => a < i ∧ b < i | _=>True
private def Tape.val (T : Tape ι) : List (MvPolynomial ι F2) := T.gates.foldl (fun s g=>s++[evalGate (fun i=>MvPolynomial.X i) s g]) []
private def append (T : Tape ι) (g : Gate ι) (h : ok T.gates.length g) : Tape ι :=
  ⟨T.gates++[g],by
    intro i hi; by_cases hi' : i < T.gates.length
    · rw [List.getElem?_append_left hi']; exact T.good _ hi'
    · simp only [List.length_append,List.length_singleton] at hi; have he : i=T.gates.length := by omega
      subst i; rw [List.getElem?_concat_length]; cases g <;> exact h⟩
private theorem Tape.len (T : Tape ι) : T.val.length=T.gates.length := by
  have q (gs : List (Gate ι)) (vs : List (MvPolynomial ι F2)) : (gs.foldl (fun s g=>s++[evalGate (fun i=>MvPolynomial.X i) s g]) vs).length=vs.length+gs.length := by
    induction gs generalizing vs with
    | nil => simp
    | cons a gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
  exact (q _ []).trans (Nat.zero_add _)
private def Has (T : Tape ι) (p : MvPolynomial ι F2) := ∃ i,i<T.gates.length ∧ T.val.getD i 0=p
private structure Ext (T U : Tape ι) (k : ℕ) : Prop where
  len : U.gates.length=T.gates.length+k
  preserve : ∀ i,i<T.gates.length→U.val.getD i 0=T.val.getD i 0
private theorem Ext.trans {T U V : Tape ι} {k l} (e : Ext T U k) (f : Ext U V l) : Ext T V (k+l) := ⟨by rw [f.len,e.len,Nat.add_assoc],fun i hi=>(f.preserve _ (by rw [e.len]; omega)).trans (e.preserve _ hi)⟩
private theorem Ext.keep {T U : Tape ι} {k v} (e : Ext T U k) (h : Has T v) : Has U v := by
  obtain ⟨i,hi,hv⟩ := h; exact ⟨i,by rw [e.len]; omega,(e.preserve _ hi).trans hv⟩
private theorem emit (T : Tape ι) (g : Gate ι) (h : ok T.gates.length g) : ∃ U,Ext T U 1 ∧ Has U (evalGate (fun i=>MvPolynomial.X i) T.val g) := by
  let U := append T g h; have hl : U.gates.length=T.gates.length+1 := by simp [U,append]
  have hv : U.val=T.val++[evalGate (fun i=>MvPolynomial.X i) T.val g] := by simp [U,append,Tape.val,List.foldl_append]
  refine ⟨U,⟨hl,?_⟩,T.gates.length,by omega,?_⟩
  · intro i hi; rw [hv]; unfold List.getD; rw [List.getElem?_append_left (by rwa [T.len])]
  · rw [hv]; unfold List.getD; rw [←T.len,List.getElem?_concat_length]; rfl
private theorem build (e : E ι) (T : Tape ι) : ∃ U, Ext T U e.size ∧ Has U e.val := by
  induction e generalizing T with
  | var v => exact emit T (.input v) trivial
  | zero => simpa [val,size,evalGate] using emit T (.constant 0) trivial
  | add a b ih jh =>
    obtain ⟨U,r,h⟩ := ih T; obtain ⟨V,s,k⟩ := jh U; obtain ⟨i,hi,ei⟩ := s.keep h; obtain ⟨j,hj,ej⟩ := k
    obtain ⟨W,t,hw⟩ := emit V (.add i j) ⟨hi,hj⟩; change Has W (V.val.getD i 0+V.val.getD j 0) at hw; rw [ei,ej] at hw
    exact ⟨W,(r.trans s).trans t,hw⟩
  | mul a b ih jh =>
    obtain ⟨U,r,h⟩ := ih T; obtain ⟨V,s,k⟩ := jh U; obtain ⟨i,hi,ei⟩ := s.keep h; obtain ⟨j,hj,ej⟩ := k
    obtain ⟨W,t,hw⟩ := emit V (.mul i j) ⟨hi,hj⟩; change Has W (V.val.getD i 0*V.val.getD j 0) at hw; rw [ei,ej] at hw
    exact ⟨W,(r.trans s).trans t,hw⟩

theorem compile (e : E ι) : ∃ c : ArithmeticCircuit ι, evalCircuit c (fun i=>MvPolynomial.X i : ι→MvPolynomial ι F2)=e.val ∧ circuitSize c=e.size := by
  let T : Tape ι := ⟨[],by simp⟩; obtain ⟨U,t,i,hi,he⟩ := build e T
  exact ⟨⟨U.gates,i,hi,U.good⟩,he,by simpa [T,circuitSize] using t.len⟩
end E
end P06GroupedStar.FM

-- Source module: GroupedPhysicalStep
noncomputable section
open Classical MvPolynomial
namespace P06GroupedStar.FM
variable {m : ℕ} {b : Fin m→Bool}
abbrev ExprJ (b : Fin m→Bool) := E (jointVariables m b)

def Good (e : ExprJ b) (q : Poly (2*m+1)) (d : ℕ) : Prop := e.val.totalDegree ≤ d ∧
    aeval (zeroPlaceholders m b) e.val = 0 ∧ aeval (substituteGenerators m b) e.val=q

def gen (b : Fin m→Bool) (q : Poly (2*m+1)) (h : q∈originalGenerators m b) : ExprJ b := .var (.inr (Classical.choose (generator_has_placeholder m b q h)))
theorem good_gen (q : Poly (2*m+1)) (h : q∈originalGenerators m b) : Good (gen b q h) q 1 :=
  ⟨generatorPlaceholder_degree m b q h,generatorPlaceholder_zero m b q h,generatorPlaceholder_actual m b q h⟩

theorem good_zero : Good (.zero : ExprJ b) 0 0 := by simp [Good,E.val]
theorem Good.grow {e : ExprJ b} {q i j} (h : Good e q i) (hh : i≤j) : Good e q j := ⟨h.1.trans hh,h.2⟩
theorem Good.plus {e f : ExprJ b} {p q d} (he : Good e p d) (hf : Good f q d) : Good (.add e f) (p+q) d :=
  ⟨(totalDegree_add _ _).trans (max_le he.1 hf.1),by simp [E.val,he.2.1,hf.2.1],by simp [E.val,he.2.2,hf.2.2]⟩
theorem Good.timesVar {e : ExprJ b} {p d} (v : Fin (2*m+1)) (he : Good e p d) : Good (.mul (.var (.inl v)) e) (P06GroupedStar.X v*p) (d+1) := by
  refine ⟨(totalDegree_mul _ _).trans ?_,?_,?_⟩
  · have hd := he.1; have hv := jointSourceVariable_degree m b v; change (jointSourceVariable m b v).totalDegree+e.val.totalDegree ≤ d+1; omega
  · simp [E.val,he.2.1]
  · change aeval _ (jointSourceVariable m b v * e.val)=_; rw [map_mul,jointSourceVariable_actual,he.2.2]

def prefixTarget (i : Fin m) := P06GroupedStar.X (xVar m)*(1+P06GroupedStar.X (pVar m i))

theorem startExpr (i : Fin m) (h : i.val=0 ∨ b i=true) : ∃ e : ExprJ b, Good e (prefixTarget i) 2 ∧ e.size≤20 := by
  let x := P06GroupedStar.X (xVar m); let y := P06GroupedStar.X (yVar m i); let p := P06GroupedStar.X (pVar m i)
  have h1 := firstPrefixClauses_present m b i h
  have ha := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.1); have hb := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2)
  have hd := ha.plus hb
  have hh := (good_gen _ (branch_mem_generators m b i)).grow (show 1≤2 by decide) |>.plus (hd.timesVar (xVar m))
  rw [firstPrefixIndicatorSum,←firstPrefixStep] at hh
  exact ⟨_,hh,by simp [gen,E.size]⟩

theorem nextExpr (i : Fin m) (h : ¬(i.val=0 ∨ b i=true)) (e : ExprJ b)
    (he : Good e (prefixTarget (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m)) 2) :
    ∃ f : ExprJ b, Good f (prefixTarget i) 2 ∧ f.size≤e.size+20 := by
  let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
  have h1 := laterPrefixClauses_present m b i h
  have ha := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.1)
  have hb := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2.1)
  have hc := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2.2.1)
  have hd := good_gen _ (prefixClause_mem_generators _ _ _ _ h1.2.2.2)
  have hdef := ((ha.plus hb).plus hc).plus hd
  have hbr := (good_gen _ (branch_mem_generators m b i)).timesVar (pVar m j)
  have hh := (he.plus hbr).plus (hdef.timesVar (xVar m))
  rw [laterPrefixIndicatorSum] at hh; unfold prefixTarget at hh
  rw [←laterPrefixStep] at hh
  exact ⟨_,hh,by simp [E.size,gen]⟩

end P06GroupedStar.FM

-- Source module: GroupedPhysicalUpper
noncomputable section
open Classical MvPolynomial
namespace P06GroupedStar.FM
variable {m : ℕ} {b : Fin m→Bool}

def ended (b : Fin m→Bool) (k : ℕ) := (blockEnds m b).filter fun i=>i.val<k
def tailTarget (b : Fin m→Bool) (k : ℕ) := P06GroupedStar.X (xVar m)*(1+∏ i∈ended b k, P06GroupedStar.X (pVar m i))

private theorem ended_step (i : Fin m) : ended b (i.val+1) = if i∈blockEnds m b then insert i (ended b i.val) else ended b i.val := by
  ext j; by_cases same : j=i
  · subst j; by_cases he : i∈blockEnds m b <;> simp [ended,he]
  · have ne : j.val≠i.val := fun e=>same (Fin.ext e)
    have order : j ≤ i ↔ j < i := ⟨fun h=>lt_of_le_of_ne h same,le_of_lt⟩
    by_cases he : i∈blockEnds m b <;> simp [ended,same,he,order]
private theorem prev_not_end (i : Fin m) (h : ¬(i.val=0 ∨ b i=true)) :
    (⟨i.val-1,by have := i.isLt; omega⟩ : Fin m) ∉ blockEnds m b := by
  have nz : i.val≠0 := fun e=>h (.inl e)
  have hi : i.val-1+1=i.val := by omega
  simp [blockEnds,hi,i.isLt,show b i≠true from fun p=>h (.inr p)]

def Packed (b : Fin m→Bool) (k : ℕ) := ∃ A H : ExprJ b,
  Good A (tailTarget b k) ((ended b k).card+1) ∧
  (∀ j : Fin m,j.val+1=k→j∉blockEnds m b→Good H (prefixTarget j) 2) ∧
  A.size+H.size ≤ 26*k+2

theorem accumulate (b : Fin m→Bool) (k : ℕ) (hk : k≤m) : Packed b k := by
  induction k with
  | zero =>
    have he : ended b 0=∅ := by simp [ended]
    have ht : tailTarget b 0=0 := by simp [tailTarget,he,CharTwo.add_self_eq_zero]
    exact ⟨.zero,.zero,by rw [ht,he]; exact good_zero.grow (Nat.zero_le _),by intro j hj; omega,by simp [E.size]⟩
  | succ k ih =>
    let i : Fin m := ⟨k,by omega⟩
    obtain ⟨A,H,hA,hH,sz⟩ := ih (by omega)
    have genStep : ∃ F : ExprJ b, Good F (prefixTarget i) 2 ∧ F.size≤H.size+20 := by
      by_cases start : i.val=0 ∨ b i=true
      · obtain ⟨e,he,hs⟩ := startExpr i start; exact ⟨e,he,by omega⟩
      · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
        have hn : i.val≠0 := fun z=>start (.inl z)
        exact nextExpr i start H (hH j (by change i.val-1+1=i.val; omega) (prev_not_end i start))
    obtain ⟨F,hF,sF⟩ := genStep
    by_cases last : i∈blockEnds m b
    · have hset : ended b (k+1)= insert i (ended b k) := by simpa [i,last] using ended_step (b:=b) i
      have hn : i∉ended b k := by simp [i,ended]
      have hc : (ended b (k+1)).card=(ended b k).card+1 := by rw [hset,Finset.card_insert_of_notMem hn]
      have hs := (hF.grow (show 2≤(ended b k).card+1+1 by omega)).plus (hA.timesVar (pVar m i))
      have eq : prefixTarget i+P06GroupedStar.X (pVar m i)*tailTarget b k=tailTarget b (k+1) := by
        unfold prefixTarget tailTarget; rw [hset,Finset.prod_insert hn]; exact (blockTailTelescope_step ..).symm
      rw [eq,←hc] at hs
      exact ⟨_,.zero,hs,by intro j hj h; have e : j=i := Fin.ext (by change j.val=k; omega); exact (h (e ▸ last)).elim,by simp only [E.size]; omega⟩
    · have hset : ended b (k+1)=ended b k := by simpa [last] using ended_step (b:=b) i
      have eq : tailTarget b (k+1)=tailTarget b k := by simp only [tailTarget,hset]
      exact ⟨A,F,by rw [eq,hset]; exact hA,by intro j hj _; have e : j=i := Fin.ext (by change j.val=k; omega); exact e ▸ hF,by omega⟩

theorem reaches_general (m : ℕ) (b : Fin m→Bool) (shape : BlockShape m b) : ∃ C : certificateCircuit m b,
    circuitIsIPSCertificate m b C ∧ (evalCircuit C (fun i=>MvPolynomial.X i : jointVariables m b→JointPoly m b)).totalDegree ≤ blockCount m b+1 ∧
    circuitSize C ≤ 32*(m+blockCount m b+1) := by
  obtain ⟨hm,hfirst⟩ := shape
  obtain ⟨A,H,ha,_,s⟩ := accumulate b m le_rfl
  have eq : ended b m=blockEnds m b := by ext i; simp [ended,i.isLt]
  have hc : (ended b m).card=blockCount m b := by rw [eq,blockEnds_card_eq_starts b hm hfirst]; rfl
  let u := 1+P06GroupedStar.X (xVar m); let g := groupedFallback m b
  have hU := good_gen _ (unit_mem_generators m b); have hG := good_gen _ (groupFallback_mem_generators m b)
  have hs := ((hU.plus hG).grow (show 1≤(ended b m).card+1 by omega)).plus ha
  have actual : u+g+tailTarget b m=1 := by unfold u g groupedFallback tailTarget blockTailPolynomial; rw [eq]; exact completeGroupedCertificateIdentity _ _
  change Good _ (u+g+tailTarget b m) _ at hs
  rw [actual,hc] at hs
  let e := E.add (E.add (gen b u (unit_mem_generators m b)) (gen b g (groupFallback_mem_generators m b))) A
  have he : Good e 1 (blockCount m b+1) := hs
  obtain ⟨C,ev,csize⟩ := E.compile e
  refine ⟨C,?_,?_,?_⟩
  · unfold circuitIsIPSCertificate; rw [ev]; exact he.2
  · rw [ev]; exact he.1
  · rw [csize]; simp only [e,E.size,gen]; omega

end P06GroupedStar.FM

-- Source module: GroupedMaskTables
namespace P06GroupedStarMasks

/-- The table encoding is `2 * mask + generatorUsed`. -/
def merge (a b : Nat) : Nat :=
  2 * Nat.land (a / 2) (b / 2) +
    if a % 2 == 1 || b % 2 == 1 then 1 else 0

def compatible (a b : Nat) : Bool :=
  if a % 2 == 1 || b % 2 == 1 then
    (((List.range 5).filter fun i => (Nat.land (a / 2) (b / 2)).testBit i).length % 2 == 0)
  else true

def closed (xs : List Nat) : Bool :=
  xs.all fun a => xs.all fun b => xs.contains (merge a b)

def included (xs ys : List Nat) : Bool := xs.all ys.contains

def allCompatible (xs ys : List Nat) : Bool :=
  xs.all fun a => ys.all fun b => compatible a b

def L00 : List Nat := [1, 7, 17, 24, 62]
def L00all : List Nat := [0, 1, 7, 17, 24, 62]
def L01 : List Nat := [0, 1, 62]
def L10 : List Nat := [0, 1, 7, 62]
def L11 : List Nat := [0, 1, 62]

def E00 : List Nat := [0, 1, 32]
def E01 : List Nat := [0, 1, 62]
def E10 : List Nat := [0, 1, 56]
def E11 : List Nat := [0, 1, 62]

def G00 : List Nat := [0,1,3,5,7,8,9,11,16,17,20,21,32,36,46]
def G01 : List Nat := [1,21,37]
def G10 : List Nat := [1,49]
def G11 : List Nat := [1,49]

/-- Closed families for any number of nonempty blocks. -/
theorem nonempty_families_closed :
    closed L00 = true ∧ closed L00all = true ∧
    closed L01 = true ∧ closed L10 = true ∧ closed L11 = true := by decide

/-- Each empty-block family is closed under adding any nonempty block,
including the identity corresponding to zero nonempty blocks. -/
theorem empty_families_closed :
    included [32] E00 = true ∧ included [62] E01 = true ∧
    included [56] E10 = true ∧ included [62] E11 = true ∧
    (E00.all fun a => L00all.all fun b => E00.contains (merge a b)) = true ∧
    (E01.all fun a => L01.all fun b => E01.contains (merge a b)) = true ∧
    (E10.all fun a => L10.all fun b => E10.contains (merge a b)) = true ∧
    (E11.all fun a => L11.all fun b => E11.contains (merge a b)) = true := by decide

/-- The five cost-one core signatures for 00 and the single cost-one
signatures for 01 and 10 are compatible with their nonempty families.
The 00 cost-zero core is checked against the larger family including
an extra-cost local mask. The 11 case has no core of cost at most one. -/
theorem budget_one_compatibility :
    allCompatible [32] L00all = true ∧
    allCompatible [0, 1, 7, 8, 46] L00 = true ∧
    allCompatible [37] L01 = true ∧
    allCompatible [49] L10 = true := by decide

/-- With an empty block, all core signatures are covered without a
cost restriction. -/
theorem empty_compatibility :
    allCompatible G00 E00 = true ∧ allCompatible G01 E01 = true ∧
    allCompatible G10 E10 = true ∧ allCompatible G11 E11 = true := by decide

end P06GroupedStarMasks

-- Source module: GroupedMaskCore
namespace P06GroupedStarMasks

/-- Core points use bits x, y₀, y₁, p₀, p₁, in that order. -/
def coreFactor (j a : Nat) : Bool :=
  if j < 5 then a.testBit j
  else if j == 5 then !(a.testBit 0)
  else if j == 6 then a.testBit 0 && a.testBit 1
  else if j == 7 then a.testBit 0 && a.testBit 2
  else if j == 8 then !(a.testBit 1) && !(a.testBit 3)
  else if j == 9 then a.testBit 1 && a.testBit 3
  else
    let ap := (j - 10) / 2 == 1
    let y := (j - 10) % 2 == 1
    let forbiddenP := !(ap && !y)
    (a.testBit 3 == ap) && (a.testBit 2 == y) &&
      (a.testBit 4 == forbiddenP)

def pointMask (p : Nat → Bool) : Nat :=
  (List.range 32).foldl (fun acc a => if p a then acc + 2 ^ a else acc) 0

def globalPointMask (h k : Bool) : Nat := pointMask fun a =>
  (!(h || k) || a.testBit 0) &&
    (!h || (!(a.testBit 1) && !(a.testBit 2))) &&
    (!k || a.testBit 4)

def coreFactors : List (Nat × Bool) :=
  (List.range 14).map fun j => (pointMask (coreFactor j), decide (5 ≤ j))

def addFactor (states : List (Nat × Bool)) (f : Nat × Bool) : List (Nat × Bool) :=
  (states ++ states.map fun s => (Nat.land s.1 f.1, s.2 || f.2)).eraseDups

def coreStates (h k : Bool) : List (Nat × Bool) :=
  coreFactors.foldl addFactor [(globalPointMask h k, h || k)]

def parityOn (v : Nat) (positions : List Nat) : Nat :=
  (positions.filter v.testBit).length % 2

def coreKey (s : Nat × Bool) : Nat :=
  2 * (parityOn s.1 [0,24] +
    2 * parityOn s.1 [3,5,7,13,15,27] +
    4 * parityOn s.1 [2,24] +
    8 * parityOn s.1 [13,15,25,27] +
    16 * parityOn s.1 [25]) + if s.2 then 1 else 0

def everyCoreKeyIn (h k : Bool) (keys : List Nat) : Bool :=
  (coreStates h k).all fun s => keys.contains (coreKey s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The enumerated source factors generate no core signatures outside the
four previously stated tables. Cost is deliberately not asserted here. -/
theorem source_core_keys_in_tables :
    everyCoreKeyIn false false G00 = true ∧
    everyCoreKeyIn false true G01 = true ∧
    everyCoreKeyIn true false G10 = true ∧
    everyCoreKeyIn true true G11 = true := by decide

/-- Core choices of cost at most one: the global factors count toward cost,
and a remaining unit of budget permits at most one of the fourteen factors. -/
def coreBudgetStates (h k : Bool) : List ((Nat × Bool) × Nat) :=
  let initial := (globalPointMask h k, h || k)
  if h && k then []
  else if h || k then [(initial, 1)]
  else [(initial, 0)] ++
    coreFactors.map (fun f => ((Nat.land initial.1 f.1, initial.2 || f.2), 1))

def coreBudgetCompatible : Bool :=
  (coreBudgetStates false false).all (fun s =>
    if s.2 == 0 then coreKey s.1 == 32
    else [0, 1, 7, 8, 32, 46].contains (coreKey s.1)) &&
  (coreBudgetStates false true).all (fun s => coreKey s.1 == 37) &&
  (coreBudgetStates true false).all (fun s => coreKey s.1 == 49) &&
  (coreBudgetStates true true).isEmpty

set_option maxRecDepth 100000 in
/-- All core choices within budget one have exactly the signatures used
by the finite compatibility check. -/
theorem source_core_budget_one : coreBudgetCompatible = true := by decide

end P06GroupedStarMasks

-- Source module: GroupedMaskLocal
namespace P06GroupedStarMasks

/-- A local point has x and state `y + 2*p`. The five selectable factors
are y, p, x*y, (1+y)*(1+p), and y*p. -/
def localFactor (j : Nat) (x : Bool) (s : Nat) : Bool :=
  if j == 0 then s.testBit 0
  else if j == 1 then s.testBit 1
  else if j == 2 then x && s.testBit 0
  else if j == 3 then !(s.testBit 0) && !(s.testBit 1)
  else s.testBit 0 && s.testBit 1

def localValue (h k : Bool) (z : Nat) (x : Bool) (s : Nat) : Bool :=
  (!h || !(s.testBit 0)) && (!k || s.testBit 1) &&
    (List.range 5).all (fun j => !(z.testBit j) || localFactor j x s)

def bitNat (b : Bool) : Nat := if b then 1 else 0

def localKey (h k : Bool) (z : Nat) : Nat :=
  let f := localValue h k z
  2 * (bitNat (f false 0 != f false 2) +
    2 * bitNat (f true 0 != f true 2) +
    4 * bitNat (f false 1 != f false 2) +
    8 * bitNat (f true 1 != f true 2) +
    16 * bitNat (f true 2)) +
    bitNat (z.testBit 2 || z.testBit 3 || z.testBit 4)

def popFive (z : Nat) : Nat := ((List.range 5).filter z.testBit).length

def localKeysIn (h k : Bool) (allowed : List Nat) (count : Nat → Bool) : Bool :=
  (List.range 32).all fun z => !count z || allowed.contains (localKey h k z)

/-- The empty-block keys. -/
theorem source_local_empty :
    localKey false false 0 = 32 ∧ localKey false true 0 = 62 ∧
    localKey true false 0 = 56 ∧ localKey true true 0 = 62 := by decide

/-- Every nonempty choice has a key in the advertised families. -/
theorem source_local_nonempty :
    localKeysIn false false L00all (fun z => z != 0) = true ∧
    localKeysIn false true L01 (fun z => z != 0) = true ∧
    localKeysIn true false L10 (fun z => z != 0) = true ∧
    localKeysIn true true L11 (fun z => z != 0) = true := by decide

/-- With zero excess cost, exactly one local factor is selected. -/
theorem source_local_zero_excess :
    localKeysIn false false L00 (fun z => popFive z == 1) = true ∧
    localKeysIn false true L01 (fun z => popFive z == 1) = true ∧
    localKeysIn true false L10 (fun z => popFive z == 1) = true ∧
    localKeysIn true true L11 (fun z => popFive z == 1) = true := by decide

/-- Repeated empty blocks preserve the same finite families. -/
theorem empty_families_idempotent :
    closed E00 = true ∧ closed E01 = true ∧
    closed E10 = true ∧ closed E11 = true := by decide

end P06GroupedStarMasks

-- Source module: GroupedDualPoints
noncomputable section
open scoped BigOperators
open Classical
namespace P06GroupedStar.Dual
open P06GroupedStarMasks
abbrev Row := Fin 5

def cpts : Row → Finset ℕ := ![{0,24},{3,5,7,13,15,27},{2,24},{13,15,25,27},{25}]
def lpts : Row → Finset ℕ := ![{0,2},{0,2},{1,2},{1,2},{2}]
def xrow : Row → Bool := ![false,true,false,true,true]
def ix {I : Type*} := ℕ × (I→ℕ)
def ofB (b : Bool) : F2 := if b then 1 else 0
@[simp] theorem ofB_and (a b : Bool) : ofB (a&&b)=ofB a*ofB b := by cases a <;> cases b <;> simp [ofB]
@[simp] theorem ofB_neg (a : Bool) : ofB (!a)=1+ofB a := by cases a <;> decide

def cg (h k : Bool) (a : ℕ) := (!(h||k) || a.testBit 0) && (!h || (!(a.testBit 1) && !(a.testBit 2))) && (!k || a.testBit 4)
def lg (h k : Bool) (s : ℕ) := (!h || !(s.testBit 0)) && (!k || s.testBit 1)
def cr (h k : Bool) (f : ℕ→F2) (r : Row) : F2 := ∑ a∈(cpts r).filter (fun a=>cg h k a), f a
def lr (h k : Bool) (f : Bool→ℕ→F2) (r : Row) : F2 := ∑ s∈(lpts r).filter (fun s=>lg h k s), f (xrow r) s

theorem coord_constant (r : Row) {a : ℕ} (ha : a∈cpts r) : a.testBit 0=xrow r := by
  have h : ∀i : Row,(cpts i).filter (fun p=>p.testBit 0 ≠ xrow i) = ∅ := by decide
  by_contra bad
  have hz : a ∈ (cpts r).filter (fun p=>p.testBit 0 ≠ xrow r) := Finset.mem_filter.mpr ⟨ha,bad⟩
  rw [h r] at hz; exact Finset.notMem_empty _ hz

variable {I : Type*} [Fintype I]
def functional (f : ℕ→(I→ℕ)→F2) := ∑ r : Row,∑ a∈cpts r,∑ u∈Fintype.piFinset (fun _ : I=>lpts r), f a u

theorem functional_zero : functional (fun _ _ => (0:F2) : ℕ→(I→ℕ)→F2)=0 := by simp [functional]
theorem functional_sum {J : Type*} (s : Finset J) (f : J→ℕ→(I→ℕ)→F2) :
    functional (fun a u => ∑ j∈s,f j a u) = ∑ j∈s,functional (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [functional]
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; change (∑r, ∑a∈cpts r,∑u∈Fintype.piFinset (fun _:I=>lpts r), (f j a u+∑x∈s,f x a u))=_
                         simp only [Finset.sum_add_distrib]; exact congrArg (functional (f j)+·) ih

theorem tensor_contract (f : ℕ→F2) (g : I→Bool→ℕ→F2) (h k : Bool) :
    functional (fun a u => (ofB (cg h k a)*f a)*(∏ i,ofB (lg h k (u i))*g i (a.testBit 0) (u i))) =
    ∑ r : Row, cr h k f r * ∏ i,lr h k (g i) r := by
  apply Finset.sum_congr rfl; intro r _
  have localSum : (∑u∈Fintype.piFinset (fun _:I=>lpts r),∏ i,ofB (lg h k (u i))*g i (xrow r) (u i)) = ∏i,lr h k (g i) r := by
    rw [←Finset.prod_univ_sum (fun _ : I=>lpts r) (fun i s=>ofB (lg h k s)*g i (xrow r) s)]
    apply Finset.prod_congr rfl; intro i _; unfold lr; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _; by_cases p : lg h k s=true <;> simp [p,ofB]
  rw [cr,Finset.sum_filter,Finset.sum_mul]; apply Finset.sum_congr rfl; intro a ha
  rw [←Finset.mul_sum,coord_constant r ha,localSum]; by_cases p : cg h k a=true <;> simp [p,ofB]

def sig {I : Type*} [Fintype I] (h k : Bool) (f : ℕ→F2) (g : I→Bool→ℕ→F2) := ∑r : Row, cr h k f r*∏i,lr h k (g i) r

theorem functional_one : functional (fun _ _ => (1:F2) : ℕ→(I→ℕ)→F2)=1 := by
  have e := tensor_contract (fun _=>1) (fun _ : I=>fun _ _=>1) false false
  have massC : ∀r : Row,cr false false (fun _=>1) r=if r=4 then 1 else 0 := by decide
  have massL : lr false false (fun _ _=>1) 4=1 := by decide
  simp only [cg,lg,Bool.false_or,Bool.not_false,Bool.true_or,Bool.true_and,ofB,if_true,one_mul,Finset.prod_const_one, mul_one] at e
  rw [e]; simp_rw [massC]; rw [Finset.sum_eq_single 4]
  · simp [massL]
  · intro i _ ne; simp [ne]
  · simp

end P06GroupedStar.Dual

-- Source module: GroupedAtoms
noncomputable section
open Classical P06GroupedStarMasks
open scoped BigOperators
namespace P06GroupedStar.Dual
inductive Atom (I : Type*) where
  | zero
  | core (j : Fin 14)
  | loc (i : I) (j : Fin 5)
  | globalH
  | globalJ
  deriving DecidableEq

def IsGen {I : Type*} : Atom I → Prop
  | .zero | .globalH | .globalJ => True
  | .core j => 5≤j.val
  | .loc _ j => 2≤j.val

def val {I : Type*} [Fintype I] (z : Atom I) (a : ℕ) (u : I→ℕ) : F2 := match z with
  | .zero => 0
  | .core j => ofB (coreFactor j.val a)
  | .loc i j => ofB (localFactor j.val (a.testBit 0) (u i))
  | .globalH => ofB (cg true false a) * ∏ i,ofB (lg true false (u i))
  | .globalJ => ofB (cg false true a) * ∏ i,ofB (lg false true (u i))

end P06GroupedStar.Dual

-- Source module: GroupedDualGlobal
noncomputable section
open scoped BigOperators
open Classical
namespace P06GroupedStar.Dual
variable {I : Type*} [Fintype I]

theorem sum5 (v : Row→F2) : ∑ r,v r = v 0 + v 1 + v 2 + v 3 + v 4 := by simp [Fin.sum_univ_succ,add_assoc]

theorem globalY (k : Bool) (f : ℕ→F2) (g : I→Bool→ℕ→F2) : sig true k f g=0 := by
  have cf : ∀ (k : Bool) (r : Row), (cpts r).filter (fun z=>cg true k z)=if r=3 ∨ r=4 then {25} else ∅ := by decide
  have lf : ∀ k : Bool,(lpts 3).filter (fun z=>lg true k z)={2} ∧ (lpts 4).filter (fun z=>lg true k z)={2} := by decide
  have eq (i : I) : lr true k (g i) 3 = lr true k (g i) 4 := by simp [lr,(lf k).1,(lf k).2,xrow]
  unfold sig; rw [sum5]; simp [cr,cf,eq,CharTwo.add_self_eq_zero]

theorem globalP (f : ℕ→F2) (g : I→Bool→ℕ→F2) : sig false true f g=0 := by
  let N : Row→Finset ℕ := ![∅,{27},∅,{25,27},{25}]
  have cf : ∀r : Row,(cpts r).filter (fun z=>cg false true z)=N r := by decide
  have lf : ∀r : Row,(lpts r).filter (fun z=>lg false true z)={2} := by decide
  let P := ∏i,g i true 2
  have eq (r : Row) (h : xrow r=true) : (∏i,lr false true (g i) r)=P := by simp [P,lr,lf,h]
  have c3 : cr false true f 3=f 25+f 27 := by rw [cr,cf]; change (∑ a∈({25,27}:Finset ℕ),f a)=_; rw [Finset.sum_insert (by decide),Finset.sum_singleton]
  unfold sig; rw [sum5,c3,eq 1 rfl,eq 3 rfl,eq 4 rfl]
  have c0 : cr false true f 0=0 := by simp [cr,cf,N]
  have c1 : cr false true f 1=f 27 := by simp [cr,cf,N]
  have c2 : cr false true f 2=0 := by simp [cr,cf,N]
  have c4 : cr false true f 4=f 25 := by simp [cr,cf,N]
  rw [c0,c1,c2,c4,add_mul]; simp only [zero_mul,zero_add,add_zero]
  calc _ = (f 27*P+f 27*P)+(f 25*P+f 25*P) := by ac_rfl
       _ = 0 := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero]

end P06GroupedStar.Dual

-- Source module: GroupedDualBudget
noncomputable section
open scoped BigOperators
open Classical P06GroupedStarMasks
namespace P06GroupedStar.Dual
variable {I : Type*} [Fintype I]

def rawC (s : List (Fin 14)) (a : ℕ) : F2 := (s.map fun j=>ofB (coreFactor j.val a)).prod
def rawL (s : List (Fin 5)) (x : Bool) (a : ℕ) : F2 := (s.map fun j=>ofB (localFactor j.val x a)).prod
def uses (A : List (Fin 14)) (B : I→List (Fin 5)) := (∃ j∈A,5≤j.val) ∨ ∃ i j,j∈B i ∧ 2≤j.val

private theorem ref_zero {A : List (Fin 14)} {B : I→List (Fin 5)} (h : uses A B) :
    cr false false (rawC A) 4 * (∏ i,lr false false (rawL (B i)) 4)=0 := by
  have eqc : cr false false (rawC A) 4=rawC A 25 := by simp [cr,cpts,cg]
  have eql (i : I) : lr false false (rawL (B i)) 4=rawL (B i) true 2 := by simp [lr,lpts,lg,xrow]
  rw [eqc]; simp_rw [eql]; rcases h with ⟨j,hj,hk⟩|⟨i,j,hj,hk⟩
  · have allj : ∀ j : Fin 14, 5 ≤ j.val → ofB (coreFactor j.val 25) = 0 := by decide
    have z : rawC A 25=0 := List.prod_eq_zero (List.mem_map.mpr ⟨j,hj,allj j hk⟩)
    rw [z,zero_mul]
  · have allj : ∀ j : Fin 5, 2 ≤ j.val → ofB (localFactor j.val true 2) = 0 := by decide
    have z : rawL (B i) true 2=0 := List.prod_eq_zero (List.mem_map.mpr ⟨j,hj,allj j hk⟩)
    rw [Finset.prod_eq_zero (f:=fun j=>rawL (B j) true 2) (Finset.mem_univ _) z,mul_zero]

private theorem one_choices (a : Fin 14) (b : I→Fin 5) (hg : uses [a] (fun i=>[b i])) : sig false false (rawC [a]) (fun i=>rawL [b i])=0 := by
  let c := cr false false (rawC [a]); let L (j : Row) := ∏i,lr false false (rawL [b i]) j
  have lc : ∀v : Fin 5,lr false false (rawL [v]) 0=lr false false (rawL [v]) 1 := by decide
  have ctable : ∀v : Fin 14,cr false false (rawC [v]) 0=cr false false (rawC [v]) 1 ∧ cr false false (rawC [v]) 3=0 := by decide
  have lt : L 0=L 1 := Finset.prod_congr rfl (fun i _=>lc (b i))
  have c0 : c 0=c 1 := (ctable a).1; have c3 : c 3=0 := (ctable a).2
  have kill : c 2*L 2=0 ∧ c 4*L 4=0 := by
    rcases hg with ⟨j,hj,hk⟩|⟨i,j,hj,hk⟩
    · simp only [List.mem_singleton] at hj; subst j
      have tab : ∀v : Fin 14,5≤v.val→cr false false (rawC [v]) 2=0 ∧ cr false false (rawC [v]) 4=0 := by decide
      exact ⟨by rw [show c 2=0 from (tab a hk).1,zero_mul],by rw [show c 4=0 from (tab a hk).2,zero_mul]⟩
    · simp only [List.mem_singleton] at hj; subst j
      have tab : ∀v : Fin 5,2≤v.val→lr false false (rawL [v]) 2=0 ∧ lr false false (rawL [v]) 4=0 := by decide
      have h2 : L 2=0 := Finset.prod_eq_zero (Finset.mem_univ i) (tab (b i) hk).1
      have h4 : L 4=0 := Finset.prod_eq_zero (Finset.mem_univ i) (tab (b i) hk).2
      rw [h2,h4,mul_zero,mul_zero]; exact ⟨rfl,rfl⟩
  change (∑r : Row,c r*L r)=_; rw [sum5,c0,lt,CharTwo.add_self_eq_zero,c3,zero_mul,kill.1,kill.2]; simp

theorem nonglobal (A : List (Fin 14)) (B : I→List (Fin 5)) (cost : A.length + ∑ i,(B i).length ≤ Fintype.card I+1) (hg : uses A B) :
    sig false false (rawC A) (fun i=>rawL (B i))=0 := by
  let c := cr false false (rawC A); let L (r : Row) := ∏i,lr false false (rawL (B i)) r
  have ref : c 4*L 4=0 := ref_zero hg
  by_cases missing : A=[] ∨ ∃ i,B i=[]
  · have allkill (r : Row) (hn : r≠4) : c r*L r=0 := by
      rcases missing with h|⟨i,hi⟩
      · have t : ∀r : Row,r≠4→cr false false (rawC []) r=0 := by decide
        have eq : c r=0 := by simpa only [c,h] using t r hn
        rw [eq,zero_mul]
      · have t : ∀r : Row,r≠4→lr false false (rawL []) r=0 := by decide
        have eq : L r=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact t r hn)
        rw [eq,mul_zero]
    change (∑r : Row,c r*L r)=_; exact Finset.sum_eq_zero (fun r _=>by by_cases eq : r=4; exact eq ▸ ref; exact allkill r eq)
  · have ha : A≠[] := fun h=>missing (.inl h)
    have hb (i : I) : B i≠[] := fun h=>missing (.inr ⟨i,h⟩)
    have pa : 1 ≤ A.length := List.length_pos_iff.mpr ha
    have pb (i : I) : 1 ≤ (B i).length := List.length_pos_iff.mpr (hb i)
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pb i)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hsum
    have la : A.length=1 := by omega
    have eqsum : (∑i:I, (1:ℕ))=∑i,(B i).length := by simp; omega
    have lb (i : I) : (B i).length=1 := ((Finset.sum_eq_sum_iff_of_le (fun i _=>pb i)).mp eqsum i (Finset.mem_univ _)).symm
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp la
    choose b hb using fun i=>List.length_eq_one_iff.mp (lb i)
    have eq : B=fun i=>[b i] := funext hb; rw [eq] at hg ⊢; exact one_choices a b hg

end P06GroupedStar.Dual

-- Source module: GroupedDualWords
noncomputable section
open Classical P06GroupedStarMasks
open scoped BigOperators
namespace P06GroupedStar.Dual
variable {I : Type*} [Fintype I]

def word (w : List (Atom I)) (a : ℕ) (u : I→ℕ) := (w.map (fun z=>val z a u)).prod
def sepC : Atom I→ℕ→F2
  | .zero,_ => 0
  | .core j,a => ofB (coreFactor j.val a)
  | .loc _ _,_ => 1
  | .globalH,a => ofB (cg true false a)
  | .globalJ,a => ofB (cg false true a)
def sepL (z : Atom I) (i : I) (x : Bool) (s : ℕ) : F2 := match z with
  | .loc j k => if i=j then ofB (localFactor k.val x s) else 1
  | .globalH => ofB (lg true false s)
  | .globalJ => ofB (lg false true s)
  | _ => 1

theorem val_sep (z : Atom I) (a : ℕ) (u : I→ℕ) : val z a u=sepC z a * ∏i,sepL z i (a.testBit 0) (u i) := by
  cases z with
  | zero => simp [val,sepC]
  | core j => simp [val,sepC,sepL]
  | globalH => rfl
  | globalJ => rfl
  | loc j k => simp [val,sepC,sepL,Finset.prod_ite_eq']

theorem word_sep (w : List (Atom I)) : ∃(f : ℕ→F2)(g : I→Bool→ℕ→F2),∀a u, word w a u=f a*∏i,g i (a.testBit 0) (u i) := by
  induction w with
  | nil => exact ⟨fun _=>1,fun _ _ _=>1,by simp [word]⟩
  | cons z w ih =>
    obtain ⟨f,g,he⟩:=ih
    refine ⟨fun a=>sepC z a*f a,fun i x s=>sepL z i x s*g i x s,?_⟩
    intro a u; change val z a u * word w a u=(sepC z a*f a)*∏i,sepL z i (a.testBit 0) (u i)*g i (a.testBit 0) (u i); rw [he,val_sep,Finset.prod_mul_distrib]; ac_rfl

private theorem globals_vanish (w : List (Atom I)) {h k : Bool} (hg : h=true ∨ k=true) :
    functional (fun a u=>(ofB (cg h k a)*∏i,ofB (lg h k (u i)))*word w a u)=0 := by
  obtain ⟨f,g,he⟩:=word_sep w
  have eq : (fun a u=>(ofB (cg h k a)*∏i,ofB (lg h k (u i)))*word w a u) = (fun a u=>(ofB (cg h k a)*f a)*∏i,ofB (lg h k (u i))*g i (a.testBit 0) (u i)) := by
    funext a u; rw [he,Finset.prod_mul_distrib]; ac_rfl
  rw [eq,tensor_contract]; cases h <;> cases k
  · simp at hg
  · exact globalP f g
  · exact globalY false f g
  · exact globalY true f g

def cores (w : List (Atom I)) : List (Fin 14) := w.filterMap fun z=>match z with | .core k => some k | _ => none
def locals (w : List (Atom I)) (i : I) : List (Fin 5) := w.filterMap fun z=>match z with | .loc j k => if i=j then some k else none | _ => none

private theorem pure_word (w : List (Atom I)) (hz : .zero∉w) (hh : .globalH∉w) (hj : .globalJ∉w) :
    (∀ a u, word w a u = rawC (cores w) a *∏i,rawL (locals w i) (a.testBit 0) (u i)) ∧
    (cores w).length+(∑i,(locals w i).length)=w.length := by
  induction w with
  | nil => simp [word,rawC,rawL,cores,locals]
  | cons z w ih =>
    obtain ⟨he,hc⟩:=ih (fun k=>hz (.tail _ k)) (fun k=>hh (.tail _ k)) (fun k=>hj (.tail _ k))
    cases z with
    | zero => exact (hz (.head _)).elim
    | globalH => exact (hh (.head _)).elim
    | globalJ => exact (hj (.head _)).elim
    | core j =>
      constructor
      · intro a u; change val (.core j) a u*word w a u=_; rw [he]; simp [val,rawC,cores,locals,mul_assoc]
      · simp only [cores,locals,List.filterMap_cons,List.length_cons,Option.some.injEq]; change (cores w).length+1+(∑i,(locals w i).length)=w.length+1; omega
    | loc j k =>
      have L (i : I) : locals (.loc j k::w) i=if i=j then k::locals w i else locals w i := by by_cases h : i=j <;> simp [locals,h]
      have A : cores (.loc j k::w)=cores w := rfl
      constructor
      · intro a u; change val (.loc j k) a u *word w a u=_; rw [he,A]; simp_rw [L];
        have S (i : I) : rawL (if i=j then k::locals w i else locals w i) (a.testBit 0) (u i)=(if i=j then ofB (localFactor k.val (a.testBit 0) (u i)) else 1)*rawL (locals w i) (a.testBit 0) (u i) := by by_cases h : i=j <;> simp [h,rawL]
        simp_rw [S]; rw [Finset.prod_mul_distrib]; simp [val,Finset.prod_ite_eq',mul_left_comm,mul_assoc]
      · rw [A]; simp_rw [L]; have S (i : I) : (if i=j then k::locals w i else locals w i).length=(locals w i).length+(if i=j then 1 else 0) := by by_cases h : i=j <;> simp [h]
        simp_rw [S]; rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']; omega

private theorem pure_has_generator (w : List (Atom I)) (hz : .zero∉w) (hh : .globalH∉w) (hj : .globalJ∉w) (h : ∃z∈w,IsGen z) : uses (cores w) (locals w) := by
  obtain ⟨z,hz',hgen⟩:=h; cases z with
  | zero => exact (hz hz').elim
  | globalH => exact (hh hz').elim
  | globalJ => exact (hj hz').elim
  | core k => exact .inl ⟨k,List.mem_filterMap.mpr ⟨.core k,hz',rfl⟩,hgen⟩
  | loc i k => exact .inr ⟨i,k,List.mem_filterMap.mpr ⟨.loc i k,hz',by simp⟩,hgen⟩

theorem word_vanish (w : List (Atom I)) (len : w.length≤Fintype.card I+1) (hgen : ∃z∈w,IsGen z) : functional (word w)=0 := by
  by_cases hz : .zero∈w
  · have eq : word w=(fun _ _=>0) := by funext a u; exact List.prod_eq_zero (List.mem_map.mpr ⟨.zero,hz,rfl⟩)
    rw [eq,functional_zero]
  by_cases hh : .globalH∈w
  · have eq : word w=(fun a u=>val (.globalH : Atom I) a u*word (w.erase .globalH) a u) := by funext a u; exact ((List.perm_cons_erase hh).map (fun z=>val z a u)).prod_eq
    rw [eq]; exact globals_vanish _ (h:=true) (k:=false) (.inl rfl)
  by_cases hj : .globalJ∈w
  · have eq : word w=(fun a u=>val (.globalJ : Atom I) a u*word (w.erase .globalJ) a u) := by funext a u; exact ((List.perm_cons_erase hj).map (fun z=>val z a u)).prod_eq
    rw [eq]; exact globals_vanish _ (h:=false) (k:=true) (.inr rfl)
  obtain ⟨he,hc⟩:=pure_word w hz hh hj
  have hk := nonglobal (cores w) (locals w) (hc ▸ len) (pure_has_generator w hz hh hj hgen)
  have eq := tensor_contract (rawC (cores w)) (fun i=>rawL (locals w i)) false false
  simp only [cg,lg,Bool.false_or,Bool.not_false,Bool.true_or,Bool.true_and,ofB,if_true,one_mul] at eq
  rw [funext₂ he,eq]; exact hk
end P06GroupedStar.Dual

-- Source module: GroupedDualPolynomial
noncomputable section
open scoped BigOperators
open Classical MvPolynomial
namespace P06GroupedStar.Dual
variable {I : Type*} [Fintype I]

theorem functional_const_mul (c : F2) (f : ℕ→(I→ℕ)→F2) : functional (fun a u=>c*f a u)=c*functional f := by
  unfold functional; simp_rw [Finset.mul_sum]

def exponentWord {α : Type*} (d : α→₀ℕ) := d.toMultiset.toList

theorem exponentWord_length {α : Type*} (d : α→₀ℕ) : (exponentWord d).length=d.sum (fun _ k=>k) := by rw [exponentWord,Multiset.length_toList,Finsupp.card_toMultiset]; rfl

theorem exponentWord_prod {α : Type*} (d : α→₀ℕ) (f : α→F2) : ((exponentWord d).map f).prod=d.prod (fun i n=>f i ^ n) := by
  have go : (d.toMultiset.map f).prod=d.prod (fun i n=>f i ^ n) := by
    induction d using Finsupp.induction with
    | zero => simp [Finsupp.toMultiset_zero]
    | single_add i n s _ _ ih =>
      rw [Finsupp.toMultiset_add,Multiset.map_add,Multiset.prod_add,ih,Finsupp.toMultiset_single,Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _=>pow_add _),Finsupp.prod_single_index (h:=fun i n=>f i^n) (pow_zero _)]
      simp only [←Multiset.coe_mapAddMonoidHom,(Multiset.mapAddMonoidHom f).map_nsmul,Multiset.prod_nsmul]; simp
  rw [←go,←Multiset.prod_coe,←Multiset.map_coe]; simp [exponentWord]

theorem low_moments {U V : Type*} (raw : U→Atom I) (gens : V→Atom I) (hgen : ∀j,IsGen (gens j)) (P : MvPolynomial (U⊕V) F2) (hdegree : P.totalDegree≤Fintype.card I+1) :
    functional (fun a u=>eval (Sum.elim (fun j=>val (raw j) a u) (fun j=>val (gens j) a u)) P) =
    functional (fun a u=>eval (Sum.elim (fun j=>val (raw j) a u) (fun _=>0)) P) := by
  let A : U⊕V→Atom I := Sum.elim raw gens
  let B : U⊕V→Atom I := Sum.elim raw (fun _=>.zero)
  have H (c : F2) (d : (U⊕V)→₀ℕ) (K : U⊕V→Atom I) :
      functional (fun a u=>eval (fun j=>val (K j) a u) (monomial d c))=c*functional (word ((exponentWord d).map K)) := by
    simp only [eval_monomial,←exponentWord_prod]; rw [←functional_const_mul]; congr 1; funext a u; simp only [word,List.map_map,Function.comp_def]
  have dec (K : U⊕V→Atom I) : functional (fun a u=>eval (fun j=>val (K j) a u) P)=∑d∈P.support,coeff d P*functional (word ((exponentWord d).map K)) := by
    conv_lhs => arg 1; intro a u; rw [as_sum P,map_sum]
    rw [functional_sum]; apply Finset.sum_congr rfl; intro d _; exact H _ _ _
  have main : functional (fun a u=>eval (fun j=>val (A j) a u) P) = functional (fun a u=>eval (fun j=>val (B j) a u) P) := by
    rw [dec,dec]; apply Finset.sum_congr rfl; intro d hd
    have len : (exponentWord d).length≤Fintype.card I+1 := (exponentWord_length d) ▸ (le_trans (le_totalDegree hd) hdegree)
    by_cases has : ∃ j : V,Sum.inr j∈exponentWord d
    · obtain ⟨j,hj⟩:=has
      have zA : functional (word ((exponentWord d).map A))=0 := word_vanish _ (by simpa using len) ⟨gens j,List.mem_map.mpr ⟨.inr j,hj,rfl⟩,hgen j⟩
      have zB : functional (word ((exponentWord d).map B))=0 := word_vanish _ (by simpa using len) ⟨.zero,List.mem_map.mpr ⟨.inr j,hj,rfl⟩,trivial⟩
      rw [zA,zB]
    · have eq : (exponentWord d).map A=(exponentWord d).map B := List.map_congr_left (by intro x hx; cases x with | inl i=>rfl | inr j=>exact (has ⟨j,hx⟩).elim)
      rw [eq]
  have EA (a : ℕ) (u : I→ℕ) : (fun j=>val (A j) a u)=Sum.elim (fun j=>val (raw j) a u) (fun j=>val (gens j) a u) := by funext j; cases j <;> rfl
  have EB (a : ℕ) (u : I→ℕ) : (fun j=>val (B j) a u)=Sum.elim (fun j=>val (raw j) a u) (fun _=>0) := by funext j; cases j <;> rfl
  simpa only [EA,EB] using main

theorem original_obstruction {m : ℕ} {b : Fin m→Bool} (assignment : ℕ→(I→ℕ)→Fin (2*m+1)→F2)
    (raw : Fin (2*m+1)→Atom I) (gens : Fin (originalGenerators m b).length→Atom I)
    (hraw : ∀a u i,assignment a u i=val (raw i) a u)
    (hv : ∀a u j,eval (assignment a u) ((originalGenerators m b).getD j.val 0)=val (gens j) a u)
    (hg : ∀j,IsGen (gens j)) (C : JointPoly m b) (cert : isIPSCertificate m b C) : Fintype.card I+1 < C.totalDegree := by
  by_contra! le
  have H := low_moments raw gens hg C le
  have first (a : ℕ) (u : I→ℕ) : eval (Sum.elim (fun i=>val (raw i) a u) (fun j=>val (gens j) a u)) C=1 := by
    have E := congrArg (eval (assignment a u)) cert.2
    change (eval (assignment a u)) (eval₂ MvPolynomial.C (substituteGenerators m b) C)=(eval (assignment a u)) 1 at E
    rw [←eval_assoc,map_one] at E
    have f : (fun i=>eval (assignment a u) (substituteGenerators m b i)) = Sum.elim (fun i=>val (raw i) a u) (fun j=>val (gens j) a u) := by
      funext i; cases i with | inl i=>simpa [substituteGenerators,P06GroupedStar.X] using hraw a u i | inr j=>exact hv a u j
    change eval (fun i=>eval (assignment a u) (substituteGenerators m b i)) C=1 at E
    rw [f] at E; exact E
  have second (a : ℕ) (u : I→ℕ) : eval (Sum.elim (fun i=>val (raw i) a u) (fun _ : Fin (originalGenerators m b).length=>0)) C=0 := by
    have E := congrArg (eval (assignment a u)) cert.1
    change (eval (assignment a u)) (eval₂ MvPolynomial.C (zeroPlaceholders m b) C)=(eval (assignment a u)) 0 at E
    rw [←eval_assoc,map_zero] at E
    have f : (fun i=>eval (assignment a u) (zeroPlaceholders m b i))=Sum.elim (fun i=>val (raw i) a u) (fun _=>0) := by
      funext i; cases i with | inl i=>simpa [zeroPlaceholders,P06GroupedStar.X] using hraw a u i | inr _=>exact map_zero _
    change eval (fun i=>eval (assignment a u) (zeroPlaceholders m b i)) C=0 at E
    rw [f] at E; exact E
  simp only [first,second,functional_zero,functional_one] at H; exact one_ne_zero H

end P06GroupedStar.Dual

-- Source module: GroupedRestrict
noncomputable section
open Classical P06GroupedStarMasks P06GroupedStar.Dual
open scoped BigOperators
namespace P06GroupedStar.Restrict

structure Site (m : ℕ) (b : Fin m→Bool) where
  hm : 0<m
  first : b ⟨0,hm⟩=true
  s : Fin m
  j : Fin m
  adj : s.val+1=j.val
  starts : b s=true
  cont : b j=false

namespace Site
variable {m : ℕ} {b : Fin m→Bool} (S : Site m b)
abbrev rk := positionBlock b S.hm S.first
abbrev I := {v : Fin (blockCount m b) // v≠S.rk S.j}

theorem card_I : Fintype.card S.I+1=blockCount m b := by
  have e := Fintype.card_subtype_compl (fun v : Fin (blockCount m b)=>v=S.rk S.j)
  have pos := (S.rk S.j).isLt
  simp only [Fintype.card_fin,Fintype.card_unique] at e
  change Fintype.card {v : Fin (blockCount m b) // v≠S.rk S.j}+1=_
  rw [e]; omega

theorem sj : S.s≠S.j := by intro h; have := congrArg Fin.val h; have := S.adj; omega

theorem same : S.rk S.s=S.rk S.j := by
  have a:=S.adj
  have hj : 0<S.j.val := by omega
  have eq : (⟨S.j.val-1,by have := S.j.isLt; omega⟩ : Fin m)=S.s := Fin.ext (by change S.j.val-1=S.s.val; omega)
  have h:=positionBlock_same_without_start b S.hm S.first S.j hj S.cont
  simpa only [eq] using h.symm

theorem start_core {i : Fin m} (hi : b i=true) (hr : S.rk i=S.rk S.j) : i=S.s :=
  positionBlock_injOn_starts b S.hm S.first (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.starts⟩) (hr.trans S.same.symm)

theorem not_end_start : S.s∉blockEnds m b := by
  intro he
  have a := S.adj
  have hl : S.s.val+1<m := a ▸ S.j.isLt
  have ij : (⟨S.s.val+1,hl⟩:Fin m)=S.j := Fin.ext a
  have h := (Finset.mem_filter.mp he).2
  simp only [hl,dif_pos,ij,S.cont] at h; contradiction

inductive Coordinate (ι : Type*) where
  | zero
  | core (j : Fin 5)
  | loc (i : ι) (p : Bool)

def Coordinate.bit {ι : Type*} (q : Coordinate ι) (a : ℕ) (u : ι→ℕ) := match q with
  | .zero => false
  | .core j => a.testBit j.val
  | .loc i p => (u i).testBit (if p then 1 else 0)
def Coordinate.atom {ι : Type*} : Coordinate ι→Atom ι
  | .zero => .zero
  | .core j => .core ⟨j.val,by omega⟩
  | .loc i p => .loc i (if p then 1 else 0)
theorem Coordinate.bit_val {ι : Type*} [Fintype ι] (q : Coordinate ι) (a : ℕ) (u : ι→ℕ) : ofB (q.bit a u)=val q.atom a u := by
  cases q with
  | zero => rfl
  | core j => simp only [atom,bit,val,coreFactor,j.isLt,if_true]
  | loc i p => cases p <;> rfl

def y (i : Fin m) : Coordinate S.I :=
  if i=S.s then .core 1 else if i=S.j then .core 2 else
  if h : S.rk i=S.rk S.j then .zero else if b i then .loc ⟨S.rk i,h⟩ false else .zero
def p (i : Fin m) : Coordinate S.I :=
  if i=S.s then .core 3 else if h : S.rk i=S.rk S.j then .core 4 else .loc ⟨S.rk i,h⟩ true
def coordinate (v : Fin (2*m+1)) : Coordinate S.I :=
  if v.val=0 then .core 0 else if h : v.val≤m then S.y ⟨v.val-1,by have := S.hm; omega⟩ else S.p ⟨v.val-m-1,by have := v.isLt; omega⟩

@[simp] theorem coord_x : S.coordinate (xVar m)=.core 0 := rfl
@[simp] theorem coord_y (i : Fin m) : S.coordinate (yVar m i)=S.y i := by
  have hi := i.isLt; simp [coordinate,yVar,show i.val+1≤m by omega]
@[simp] theorem coord_p (i : Fin m) : S.coordinate (pVar m i)=S.p i := by
  have h : m+i.val+1-m-1=i.val := by omega
  simp [coordinate,pVar,show ¬m+i.val+1≤m by omega,h]

def evalAt (a : ℕ) (u : S.I→ℕ) := MvPolynomial.eval (fun i=>ofB ((S.coordinate i).bit a u))

theorem at_indicator {t : ℕ} (v : Fin t→Fin (2*m+1)) (q : Fin t→Bool) (a : ℕ) (u : S.I→ℕ) :
    S.evalAt a u (pointIndicator v q)=∏ i,ofB (((S.coordinate (v i)).bit a u)==q i) := by
  unfold pointIndicator; rw [map_prod]; apply Finset.prod_congr rfl; intro i _; cases e : q i <;> cases h : (S.coordinate (v i)).bit a u <;> simp [falseAt,evalAt,X,e,h,ofB,CharTwo.add_self_eq_zero]

theorem at_axiom (v : Fin (2*m+1)) (a : ℕ) (u : S.I→ℕ) : S.evalAt a u (boolAxiom v)=0 := by
  cases h : (S.coordinate v).bit a u <;> simp [evalAt,boolAxiom,X,h,ofB,CharTwo.add_self_eq_zero]

theorem at_x (a : ℕ) (u : S.I→ℕ) : S.evalAt a u (X (xVar m))=ofB (a.testBit 0) := by simp [evalAt,X,Coordinate.bit]
theorem at_y (i : Fin m) (a : ℕ) (u : S.I→ℕ) : S.evalAt a u (X (yVar m i))=ofB ((S.y i).bit a u) := by simp [evalAt,X]
theorem at_p (i : Fin m) (a : ℕ) (u : S.I→ℕ) : S.evalAt a u (X (pVar m i))=ofB ((S.p i).bit a u) := by simp [evalAt,X]

end Site
end P06GroupedStar.Restrict

-- Source module: GroupedRestrictionTails
noncomputable section
open Classical P06GroupedStar.Dual
open scoped BigOperators
namespace P06GroupedStar.Restrict.Site
variable {m : ℕ} {b : Fin m→Bool} (S : Site m b)

theorem start_local (l : S.I) : ∃i,S.y i=.loc l false := by
  obtain ⟨i,hb,hr⟩:=positionBlock_surjective_on_starts b S.hm S.first l.val
  have ne : S.rk i≠S.rk S.j := fun eq=>l.property (hr.symm.trans eq)
  have ns : i≠S.s := fun h=>ne (h ▸ S.same)
  have nj : i≠S.j := fun h=>ne (congrArg S.rk h)
  have el : (⟨S.rk i,ne⟩:S.I)=l := Subtype.ext hr
  exact ⟨i,by simp only [y,if_neg ns,if_neg nj,dif_neg ne,hb,if_true,el]⟩

theorem ys_clear (a : ℕ) (u : S.I→ℕ) : (∀i,(S.y i).bit a u=false) ↔ a.testBit 1=false ∧ a.testBit 2=false ∧ ∀l,(u l).testBit 0=false := by
  constructor
  · intro h; refine ⟨?_,?_,?_⟩
    · have he : S.y S.s=.core 1 := by simp [y]
      have e:=h S.s; rw [he] at e; exact e
    · have he : S.y S.j=.core 2 := by simp [y,S.sj.symm]
      have e:=h S.j; rw [he] at e; exact e
    intro l; obtain ⟨i,hi⟩:=S.start_local l; simpa only [hi,Coordinate.bit,Bool.false_eq_true,if_false] using h i
  · rintro ⟨hs,hj,hl⟩ i; unfold y; split_ifs <;> first | exact hs | exact hj | exact hl _ | rfl

theorem p_at_tail (i : Fin m) (hi : i∈blockEnds m b) : S.p i=if h : S.rk i=S.rk S.j then .core 4 else .loc ⟨S.rk i,h⟩ true := by
  have ne : i≠S.s := fun h=>S.not_end_start (h ▸ hi); simp only [p,if_neg ne]

theorem ps_full (a : ℕ) (u : S.I→ℕ) : (∀i∈blockEnds m b,(S.p i).bit a u=true) ↔ a.testBit 4=true ∧ ∀l,(u l).testBit 1=true := by
  constructor
  · intro h
    obtain ⟨j,hj,ej⟩:=positionBlock_surjective_on_ends b S.hm S.first (S.rk S.j)
    refine ⟨?_,?_⟩
    · have e:=h j hj; rw [S.p_at_tail _ hj,dif_pos ej] at e; exact e
    intro l; obtain ⟨i,hi,hr⟩:=positionBlock_surjective_on_ends b S.hm S.first l.val
    have ne : S.rk i≠S.rk S.j := fun eq=>l.property (hr.symm.trans eq)
    have el : (⟨S.rk i,ne⟩:S.I)=l := Subtype.ext hr
    simpa only [S.p_at_tail _ hi,dif_neg ne,el,Coordinate.bit,if_true] using h i hi
  · rintro ⟨hj,hl⟩ i hi; rw [S.p_at_tail _ hi]; split <;> first | exact hj | exact hl _

private theorem allbits {α : Type*} (s : Finset α) (q : α→Bool) : (∏i∈s,ofB (q i))=(if ∀i∈s,q i=true then 1 else 0) := by
  by_cases h : ∀i∈s,q i=true
  · rw [if_pos h]; exact Finset.prod_eq_one (fun i hi=>by rw [h i hi]; rfl)
  · push_neg at h; obtain ⟨i,hi,bad⟩:=h; rw [if_neg (fun k=>by have :=k i hi; grind)]; exact Finset.prod_eq_zero hi (by simp [ofB,bad])

theorem at_H (a : ℕ) (u : S.I→ℕ) : S.evalAt a u (globalFallback m)=val (.globalH:Atom S.I) a u := by
  unfold globalFallback; rw [map_mul,S.at_x,map_prod]; simp_rw [map_add,map_one,S.at_y,←ofB_neg]; rw [allbits,val,allbits]
  simp only [Finset.mem_univ,true_implies,Bool.not_eq_true',S.ys_clear,cg,lg,Bool.false_or,Bool.true_or,Bool.not_true,Bool.not_false,Bool.or_false,Bool.true_and,Bool.and_true,Bool.false_and]
  by_cases hs : a.testBit 1=false <;> by_cases hj : a.testBit 2=false <;> by_cases hl : ∀l,(u l).testBit 0=false <;> cases hx : a.testBit 0 <;> simp_all [ofB]

theorem at_J (a : ℕ) (u : S.I→ℕ) : S.evalAt a u (groupedFallback m b)=val (.globalJ:Atom S.I) a u := by
  unfold groupedFallback blockTailPolynomial; rw [map_mul,S.at_x,map_prod]; simp_rw [S.at_p]; rw [allbits,val,allbits]; simp only [S.ps_full]
  simp only [Finset.mem_univ,true_implies,cg,lg,Bool.false_or,Bool.true_or,Bool.not_true,Bool.not_false,Bool.or_false,Bool.true_and,Bool.and_true,Bool.false_and]
  by_cases hp : a.testBit 4=true <;> by_cases hl : ∀l,(u l).testBit 1=true <;> cases hx : a.testBit 0 <;> simp_all [ofB]

end P06GroupedStar.Restrict.Site

-- Source module: GroupedRestrictionClauses
noncomputable section
open Classical P06GroupedStar.Dual P06GroupedStarMasks
open scoped BigOperators
namespace P06GroupedStar.Restrict.Site
variable {m : ℕ} {b : Fin m→Bool} (S : Site m b)

def Represented (P : Poly (2*m+1)) := ∃ z : Atom S.I,IsGen z ∧ ∀a u,S.evalAt a u P=val z a u

private theorem coord_equal (a d : Bool) : (a != !d)=true → a=d := by cases a <;> cases d <;> decide
private theorem eqfalse (a b : Bool) : ofB (a==false)*ofB (b==false)=ofB (!a && !b) := by cases a <;> cases b <;> decide
private theorem eqtrue (a b : Bool) : ofB (a==true)*ofB (b==true)=ofB (a && b) := by cases a <;> cases b <;> decide

theorem of_first {i : Fin m} (bi : b i=true) {P : Poly (2*m+1)} (h : P∈firstPrefixBad m i) : S.Represented P := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have equal : q 1=q 0 := coord_equal _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
  by_cases si : i=S.s
  · subst i; cases k : q 0
    · refine ⟨.core 8,show 5≤8 from by decide,?_⟩; intro a u
      rw [S.at_indicator,Fin.prod_univ_two]; simp only [Fin.val_zero,Fin.val_one,eq_self,ite_true,one_ne_zero,if_false,S.coord_y,S.coord_p,y,p,Coordinate.bit,equal,k]
      exact eqfalse _ _
    · refine ⟨.core 9,show 5≤9 from by decide,?_⟩; intro a u
      rw [S.at_indicator,Fin.prod_univ_two]; simp only [Fin.val_zero,Fin.val_one,eq_self,ite_true,one_ne_zero,if_false,S.coord_y,S.coord_p,y,p,Coordinate.bit,equal,k]
      exact eqtrue _ _
  · have ji : i≠S.j := by intro h; rw [h,S.cont] at bi; contradiction
    have hr : S.rk i≠S.rk S.j := fun e=>si (S.start_core bi e)
    let l : S.I := ⟨S.rk i,hr⟩
    have yy : S.y i=.loc l false := by simp [y,si,ji,hr,bi,l]
    have pp : S.p i=.loc l true := by simp [p,si,hr,l]
    cases k : q 0
    · refine ⟨.loc l 3,show 2≤3 from by decide,?_⟩; intro a u
      rw [S.at_indicator,Fin.prod_univ_two]; simp only [Fin.val_zero,Fin.val_one,eq_self,ite_true,one_ne_zero,if_false,S.coord_y,S.coord_p,yy,pp,Coordinate.bit,equal,k]; exact eqfalse _ _
    · refine ⟨.loc l 4,show 2≤4 from by decide,?_⟩; intro a u
      rw [S.at_indicator,Fin.prod_univ_two]; simp only [Fin.val_zero,Fin.val_one,eq_self,ite_true,one_ne_zero,if_false,S.coord_y,S.coord_p,yy,pp,Coordinate.bit,equal,k]; exact eqtrue _ _

private def code3 (x y : Bool) : Fin 14 := ⟨10+(if x then 2 else 0)+(if y then 1 else 0),by cases x <;> cases y <;> decide⟩
private theorem cost3 (x y : Bool) : 5≤(code3 x y).val := by cases x <;> cases y <;> decide
private theorem tag3 (x y z : Bool) (h : (!(prefixOK x y z))=true) (a : ℕ) : ofB (a.testBit 3==x)*(ofB (a.testBit 2==y)*ofB (a.testBit 4==z))=ofB (coreFactor (code3 x y).val a) := by
  cases x <;> cases y <;> cases z <;> simp [prefixOK] at h <;> cases h₁ : a.testBit 3 <;> cases h₂ : a.testBit 2 <;> cases h₃ : a.testBit 4 <;> simp [coreFactor,code3,h₁,h₂,h₃,ofB]
private theorem bad_stable (x y z q : Bool) (h : (!(prefixOK x y z))=true) : ofB (q==x)*(ofB (false==y)*ofB (q==z))=0 := by cases x <;> cases y <;> cases z <;> cases q <;> revert h <;> decide

theorem of_later {i : Fin m} (hp : 0 < i.val) (bi : b i=false) {P : Poly (2*m+1)} (h : P∈laterPrefixBad m i hp) : S.Represented P := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have bad : (!(prefixOK (q 0) (q 1) (q 2)))=true := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
  let prev : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
  have a := S.adj
  have si : i≠S.s := by intro h; rw [h,S.starts] at bi; contradiction
  have rank : S.rk i=S.rk prev := positionBlock_same_without_start b S.hm S.first i hp bi
  by_cases eq : i=S.j
  · have ps : prev=S.s := Fin.ext (by change i.val-1=S.s.val; rw [eq]; omega)
    refine ⟨.core (code3 (q 0) (q 1)),cost3 _ _,?_⟩; intro v u
    change S.evalAt v u (pointIndicator (fun k : Fin 3=>if k.val=0 then pVar m prev else if k.val=1 then yVar m i else pVar m i) q)=_
    rw [ps,eq,S.at_indicator,Fin.prod_univ_three]
    simp only [Fin.val_zero,Fin.val_one,Fin.val_two,eq_self,ite_true,one_ne_zero,if_false,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,S.coord_p,S.coord_y,y,p,if_neg S.sj.symm,dite_true,Coordinate.bit,mul_assoc]; exact tag3 _ _ _ bad _
  · have ps : prev≠S.s := by intro h; have :=congrArg Fin.val h; have iv : i.val-1=S.s.val := this; exact eq (Fin.ext (by omega))
    have yy : S.y i=.zero := by unfold y; split_ifs <;> simp_all
    have samep : S.p prev=S.p i := by
      unfold p; rw [if_neg ps,if_neg si]; by_cases ri : S.rk i=S.rk S.j
      · simp only [dif_pos (rank.symm.trans ri),dif_pos ri]
      · have rp : S.rk prev≠S.rk S.j := fun x=>ri (rank.trans x)
        rw [dif_neg ri,dif_neg rp]; congr 1; exact Subtype.ext rank.symm
    refine ⟨.zero,trivial,?_⟩; intro v u
    change S.evalAt v u (pointIndicator (fun k : Fin 3=>if k.val=0 then pVar m prev else if k.val=1 then yVar m i else pVar m i) q)=_
    rw [S.at_indicator,Fin.prod_univ_three]; simp only [Fin.val_zero,Fin.val_one,Fin.val_two,eq_self,ite_true,one_ne_zero,if_false,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,S.coord_p,S.coord_y,yy,samep,mul_assoc]; exact bad_stable _ _ _ _ bad

theorem of_xy (i : Fin m) : S.Represented (X (xVar m)*X (yVar m i)) := by
  have bind (z : Atom S.I) (hz : IsGen z) (h : ∀a u,ofB (a.testBit 0 && (S.y i).bit a u)=val z a u) : S.Represented (X (xVar m)*X (yVar m i)) := ⟨z,hz,fun a u=>by rw [map_mul,S.at_x,S.at_y,←ofB_and]; exact h a u⟩
  by_cases e : i=S.s
  · apply bind (.core 6) (show 5≤6 from by decide); intro a u; rw [y,if_pos e]; rfl
  by_cases f : i=S.j
  · apply bind (.core 7) (show 5≤7 from by decide); intro a u; rw [y,if_neg e,if_pos f]; rfl
  by_cases r : S.rk i=S.rk S.j
  · apply bind .zero trivial; intro a u; simp [y,e,f,r,Coordinate.bit,val,ofB]
  cases h : b i
  · apply bind .zero trivial; intro a u; simp [y,e,f,r,h,Coordinate.bit,val,ofB]
  · apply bind (.loc ⟨S.rk i,r⟩ 2) (show 2≤2 from le_rfl); intro a u; simp only [y,if_neg e,if_neg f,dif_neg r,h,if_true]; rfl

end P06GroupedStar.Restrict.Site

-- Source module: GroupedPairChoice
noncomputable section
open Classical
namespace P06GroupedStar

theorem nonunit_adjacent_pair {m : ℕ} (b : Fin m→Bool) (hm : 0<m) (hf : b ⟨0,hm⟩=true) (h : ¬AllBlocksAreUnits m b) :
    ∃ s j : Fin m,s.val+1=j.val ∧ b s=true ∧ b j=false := by
  let S := Finset.univ.filter (fun i : Fin m=>b i=false)
  have ne : S.Nonempty := by
    have ex : ∃i,b i≠true := not_forall.mp h
    obtain ⟨i,hi⟩:=ex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,Bool.eq_false_of_not_eq_true hi⟩⟩
  let j := S.min' ne
  have jm : j∈S := Finset.min'_mem S ne
  have fj : b j=false := (Finset.mem_filter.mp jm).2
  have jp : 0<j.val := by by_contra! z; have e : j=⟨0,hm⟩ := Fin.ext (by change j.val=0; omega); rw [e,hf] at fj; contradiction
  let s : Fin m := ⟨j.val-1,by have := j.isLt; omega⟩
  have adj : s.val+1=j.val := by dsimp only [s]; omega
  refine ⟨s,j,adj,?_,fj⟩
  by_contra hb; have sm : s∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.eq_false_of_not_eq_true hb⟩
  have le : j.val≤s.val := S.min'_le s sm; omega

end P06GroupedStar

-- Source module: GroupedFinal
noncomputable section
open scoped BigOperators
open Classical P06GroupedStar.Dual
namespace P06GroupedStar.Restrict.Site
variable {m : ℕ} {b : Fin m→Bool} (S : Site m b)

theorem at_original : ∀P∈originalGenerators m b,S.Represented P := by
  have B (i : Fin (2*m+1)) : S.Represented (boolAxiom i) := ⟨.zero,trivial,S.at_axiom i⟩
  have U : S.Represented (1+X (xVar m)) := ⟨.core 5,show 5≤5 from le_rfl,by intro a u; rw [map_add,map_one,S.at_x,←ofB_neg]; rfl⟩
  have H : S.Represented (globalFallback m) := ⟨.globalH,trivial,S.at_H⟩
  have J : S.Represented (groupedFallback m b) := ⟨.globalJ,trivial,S.at_J⟩
  have L (i : Fin m) : ∀P∈prefixBad m b i,S.Represented P := by
    unfold prefixBad; split
    · rename_i h
      have hi : b i=true := h.elim (fun eq=>by have e : i=⟨0,S.hm⟩ := Fin.ext eq; rw [e]; exact S.first) id
      exact fun _ hp=>S.of_first hi hp
    · rename_i h; have hi : b i=false := Bool.eq_false_of_not_eq_true (fun hh=>h (.inr hh))
      exact fun _ hp=>S.of_later (Nat.pos_of_ne_zero (fun hz=>h (.inl hz))) hi hp
  simp only [originalGenerators,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,Finset.mem_toList,Finset.mem_univ,true_implies,List.forall_mem_nil,and_true]
  repeat' apply And.intro
  all_goals first | exact B | exact U | exact S.of_xy | exact L | exact H | exact J | exact fun _=>True.intro

include S in
theorem lower_full (C : JointPoly m b) (cert : isIPSCertificate m b C) : blockCount m b+1≤C.totalDegree := by
  have rep (j : Fin (originalGenerators m b).length) : S.Represented ((originalGenerators m b).getD j.val 0) := S.at_original _ (by simp [List.getD_eq_getElem?_getD,j.isLt])
  choose g hg hval using rep
  have h := original_obstruction (fun a u i=>ofB ((S.coordinate i).bit a u)) (fun i=>(S.coordinate i).atom) g (fun a u i=>(S.coordinate i).bit_val a u) (fun a u j=>hval j a u) hg C cert
  rwa [S.card_I] at h

end P06GroupedStar.Restrict.Site

namespace P06GroupedStar

theorem grouped_completed : GroupedStarOpenTarget := by
  refine ⟨32,?_⟩; intro m b shape
  by_cases h : AllBlocksAreUnits m b
  · obtain ⟨lo,hi,C,cert,d,size⟩:=groupedStar_unitBlocks_exact m b shape h
    exact ⟨lo,hi,C,cert,d,by omega⟩
  · obtain ⟨hm,hfirst⟩:=shape
    obtain ⟨s,j,adj,bs,bj⟩:=nonunit_adjacent_pair b hm hfirst h
    let S : Restrict.Site m b := ⟨hm,hfirst,s,j,adj,bs,bj⟩
    obtain ⟨C,cert,deg,size⟩:=FM.reaches_general m b ⟨hm,hfirst⟩
    change IPSDegreeAtMost m b (classifiedDegree m b) ∧ IPSDegreeAtLeast m b (classifiedDegree m b) ∧ _
    simp only [classifiedDegree,if_neg h]
    exact ⟨⟨_,cert,deg⟩,S.lower_full,C,cert,deg,size⟩

end P06GroupedStar

theorem solution : P06GroupedStar.GroupedStarOpenTarget := P06GroupedStar.grouped_completed

#print axioms solution
