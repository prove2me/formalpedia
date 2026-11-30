-- Prove2me | solution 1 for MangasarianFJ.GenFJ.motzkin_transposition
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:30:01.01329+00:00
-- url     : https://prove2.me/submissions/7efa6dcd-2b3d-416b-a444-943ee5644247

import Mathlib

open scoped InnerProductSpace
open Set

namespace MangasarianFJ.GenFJ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Gordan: the two alternatives are mutually exclusive. -/
lemma gordan_not_both {ι : Type*} [Fintype ι] {v : ι → V} :
    ¬ ((∃ y, ∀ i, inner ℝ y (v i) < 0) ∧
      (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, w i ≠ 0) ∧ ∑ i, w i • v i = 0)) := by
  classical
  rintro ⟨⟨y, hy⟩, w, hw0, ⟨i0, hi0⟩, hwsum⟩
  have h1 : ∑ i, w i * inner ℝ y (v i) = 0 := by
    have h := congrArg (fun z => inner ℝ y z) hwsum
    rw [inner_zero_right, inner_sum] at h
    simpa only [inner_smul_right] using h
  have hsplit : ∑ i, w i * inner ℝ y (v i) =
      ∑ i ∈ Finset.univ.erase i0, w i * inner ℝ y (v i) + w i0 * inner ℝ y (v i0) := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
  have hle : ∑ i ∈ Finset.univ.erase i0, w i * inner ℝ y (v i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw0 i) (le_of_lt (hy i))
  have hlt : w i0 * inner ℝ y (v i0) < 0 :=
    mul_neg_of_pos_of_neg (lt_of_le_of_ne (hw0 i0) (Ne.symm hi0)) (hy i0)
  rw [hsplit] at h1
  linarith

/-- Gordan: if there is no strict solution, a nontrivial nonnegative combination vanishes. -/
lemma gordan_weights {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → V}
    (h : ¬ ∃ y, ∀ i, inner ℝ y (v i) < 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, w i ≠ 0) ∧ ∑ i, w i • v i = 0 := by
  classical
  have hfin : (Set.range v).Finite := Set.finite_range v
  have h0 : (0 : V) ∈ convexHull ℝ (Set.range v) := by
    by_contra hc
    have hne : (convexHull ℝ (Set.range v)).Nonempty :=
      ⟨v (Classical.arbitrary ι), subset_convexHull ℝ _ (Set.mem_range_self _)⟩
    have hconv : Convex ℝ (convexHull ℝ (Set.range v)) := convex_convexHull ℝ _
    have hcomp : IsCompact (convexHull ℝ (Set.range v)) := hfin.isCompact_convexHull ℝ
    obtain ⟨p, hpK, hmin⟩ :=
      exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv 0
    have hp0 : p ≠ 0 := by rintro rfl; exact hc hpK
    have hpp : (0:ℝ) < inner ℝ p p := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 hp0) 2
    have hge : ∀ k ∈ convexHull ℝ (Set.range v), 0 < inner ℝ p k := by
      intro k hk
      have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hpK).1 hmin k hk
      rw [inner_sub_left, inner_sub_right] at h1
      simp only [inner_zero_left, inner_sub_right, zero_sub] at h1
      linarith
    refine h ⟨-p, fun i => ?_⟩
    have := hge (v i) (subset_convexHull ℝ _ (Set.mem_range_self i))
    simpa using this
  set S : Finset V := Finset.univ.image v with hS
  have hSeq : (S : Set V) = Set.range v := by
    rw [hS, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [← hSeq] at h0
  obtain ⟨W, hW0, hW1, hWsum⟩ := Finset.mem_convexHull'.1 h0
  set j : V → ι := fun x => if hx : ∃ i, v i = x then Classical.choose hx else Classical.arbitrary ι
    with hj
  have hvj : ∀ x ∈ S, v (j x) = x := by
    intro x hx
    have hex : ∃ i, v i = x := by
      have hx' : x ∈ (S : Set V) := Finset.mem_coe.2 hx
      rw [hSeq] at hx'
      exact hx'
    simp only [hj]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  set w : ι → ℝ := fun i => ∑ x ∈ S, if j x = i then W x else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact hW0 x ‹x ∈ S›
    · exact le_refl 0
  have hwsum1 : ∑ i, w i = 1 := by
    have h : ∑ i, w i = ∑ x ∈ S, W x := by
      rw [hw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (j x)]
      · simp
      · intro i _ hi
        have hji : ¬ (j x = i) := fun h => hi h.symm
        simp [hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, hW1]
  have hwvec : ∑ i, w i • v i = 0 := by
    calc ∑ i, w i • v i = ∑ i, ∑ x ∈ S, (if j x = i then W x else 0) • v i := by
          simp only [hw, Finset.sum_smul]
      _ = ∑ x ∈ S, ∑ i, (if j x = i then W x else 0) • v i := Finset.sum_comm
      _ = ∑ x ∈ S, W x • v (j x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (j x)]
          · simp
          · intro i _ hi
            have hji : ¬ (j x = i) := fun h => hi h.symm
            simp [hji]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ x ∈ S, W x • x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hvj x hx]
      _ = 0 := hWsum
  refine ⟨w, hw0, ?_, hwvec⟩
  by_contra hall
  simp only [not_exists, ne_eq, not_not] at hall
  have hzero : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => hall i
  rw [hwsum1] at hzero
  exact one_ne_zero hzero

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma sup_orth {A B : Submodule ℝ E} : (A ⊔ B)ᗮ = Aᗮ ⊓ Bᗮ := by
  ext x
  rw [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_orthogonal,
    Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨fun u hu => h u (Submodule.mem_sup_left hu), fun u hu => h u (Submodule.mem_sup_right hu)⟩
  · rintro ⟨h1, h2⟩ u hu
    rw [Submodule.mem_sup] at hu
    obtain ⟨a, ha, b, hb, rfl⟩ := hu
    rw [inner_add_left, h1 a ha, h2 b hb, add_zero]

private lemma proj_mem (L : Submodule ℝ E) (v : E) : L.starProjection v ∈ L :=
  Submodule.starProjection_apply_mem L v

private lemma proj_id (L : Submodule ℝ E) {x : E} (hx : x ∈ L) : L.starProjection x = x :=
  Submodule.starProjection_eq_self_iff.2 hx

private lemma proj_inner (L : Submodule ℝ E) {x : E} (hx : x ∈ L) (v : E) :
    inner ℝ x (L.starProjection v) = inner ℝ x v := by
  rw [← Submodule.inner_starProjection_left_eq_right L x v, proj_id L hx]

private lemma proj_inner_self (L : Submodule ℝ E) (u : E) (v : E) :
    inner ℝ (L.starProjection u) (L.starProjection v) = inner ℝ u (L.starProjection v) := by
  rw [Submodule.inner_starProjection_left_eq_right L u (L.starProjection v),
    proj_id L (proj_mem L v)]

private lemma mem_orth_of_proj_eq_zero (L : Submodule ℝ E) {v : E}
    (hv : L.starProjection v = 0) : v ∈ Lᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← proj_inner L hu v, hv, inner_zero_right]

/-- Generalized Motzkin transposition with a subspace and a finite set of nonstrict rows. -/
theorem motzkin_affine {a : ℕ} (ha : 0 < a) (A : Fin a → E) {ι : Type*} (β : ι → E)
    (L : Submodule ℝ E) (B : Finset ι) :
    Xor (∃ y ∈ L, (∀ i, inner ℝ y (A i) < 0) ∧ (∀ j ∈ B, inner ℝ y (β j) ≤ 0))
        (∃ (y : Fin a → ℝ) (z : ι → ℝ), (∀ i, 0 ≤ y i) ∧ (∃ i, y i ≠ 0) ∧
          (∀ j ∈ B, 0 ≤ z j) ∧ (∑ i, y i • A i + ∑ j ∈ B, z j • β j) ∈ Lᗮ) := by
  classical
  have hnot : ∀ (L : Submodule ℝ E) (B : Finset ι),
      ¬ ((∃ y ∈ L, (∀ i, inner ℝ y (A i) < 0) ∧ (∀ j ∈ B, inner ℝ y (β j) ≤ 0)) ∧
        (∃ (y : Fin a → ℝ) (z : ι → ℝ), (∀ i, 0 ≤ y i) ∧ (∃ i, y i ≠ 0) ∧
          (∀ j ∈ B, 0 ≤ z j) ∧ (∑ i, y i • A i + ∑ j ∈ B, z j • β j) ∈ Lᗮ)) := by
    intro L B
    rintro ⟨⟨y, hyL, hyA, hyB⟩, y', z, hy'0, ⟨i0, hi0⟩, hz0, hzmem⟩
    have hsum0 := (Submodule.mem_orthogonal L _).1 hzmem y hyL
    rw [inner_add_right, inner_sum, inner_sum] at hsum0
    simp only [inner_smul_right] at hsum0
    have hAsum : ∑ i, y' i * inner ℝ y (A i) < 0 := by
      have hsplit : ∑ i, y' i * inner ℝ y (A i) =
          ∑ i ∈ Finset.univ.erase i0, y' i * inner ℝ y (A i) + y' i0 * inner ℝ y (A i0) := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
      have hle : ∑ i ∈ Finset.univ.erase i0, y' i * inner ℝ y (A i) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy'0 i) (le_of_lt (hyA i))
      have hlt : y' i0 * inner ℝ y (A i0) < 0 :=
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (hy'0 i0) (Ne.symm hi0)) (hyA i0)
      rw [hsplit]; linarith
    have hB : ∑ j ∈ B, z j * inner ℝ y (β j) ≤ 0 :=
      Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (hz0 j hj) (hyB j hj)
    linarith
  suffices H : ∀ n, ∀ (L : Submodule ℝ E) (B : Finset ι), B.card = n →
      Xor (∃ y ∈ L, (∀ i, inner ℝ y (A i) < 0) ∧ (∀ j ∈ B, inner ℝ y (β j) ≤ 0))
        (∃ (y : Fin a → ℝ) (z : ι → ℝ), (∀ i, 0 ≤ y i) ∧ (∃ i, y i ≠ 0) ∧
          (∀ j ∈ B, 0 ≤ z j) ∧ (∑ i, y i • A i + ∑ j ∈ B, z j • β j) ∈ Lᗮ) from
    H B.card L B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L B hB
    by_cases h1 : ∃ y ∈ L, (∀ i, inner ℝ y (A i) < 0) ∧ (∀ j ∈ B, inner ℝ y (β j) ≤ 0)
    · exact Or.inl ⟨h1, fun h2 => hnot L B ⟨h1, h2⟩⟩
    · have hno : ¬ ∃ y : E, ∀ k : Fin a ⊕ ↥B,
          inner ℝ y (Sum.elim (fun i => L.starProjection (A i))
            (fun j => L.starProjection (β j.1)) k) < 0 := by
        rintro ⟨y, hy⟩
        refine h1 ⟨L.starProjection y, proj_mem L y, ?_, ?_⟩
        · intro i
          have h := hy (Sum.inl i)
          simp only [Sum.elim_inl] at h
          rw [← proj_inner L (proj_mem L y) (A i), proj_inner_self L y (A i)]
          exact h
        · intro j hj
          have h := hy (Sum.inr ⟨j, hj⟩)
          simp only [Sum.elim_inr] at h
          rw [← proj_inner L (proj_mem L y) (β j), proj_inner_self L y (β j)]
          exact le_of_lt h
      haveI : Nonempty (Fin a ⊕ ↥B) := ⟨Sum.inl ⟨0, ha⟩⟩
      obtain ⟨w, hw0, ⟨k0, hk0⟩, hwsum⟩ := gordan_weights (v := Sum.elim
        (fun i => L.starProjection (A i)) (fun j : ↥B => L.starProjection (β j.1))) hno
      rw [Fintype.sum_sum_type] at hwsum
      simp only [Sum.elim_inl, Sum.elim_inr] at hwsum
      by_cases hA : ∃ i, w (Sum.inl i) ≠ 0
      · set zf : ι → ℝ := fun j => if h : j ∈ B then w (Sum.inr ⟨j, h⟩) else 0 with hzf
        have hzf0 : ∀ j ∈ B, 0 ≤ zf j := by
          intro j hj
          simp only [hzf, dif_pos hj]
          exact hw0 _
        have hzsum : (∑ j ∈ B, zf j • L.starProjection (β j)) =
            ∑ j : ↥B, w (Sum.inr j) • L.starProjection (β j.1) := by
          rw [← Finset.sum_coe_sort B (fun j => zf j • L.starProjection (β j))]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hzf]
          rw [dif_pos j.2]
        refine Or.inr ⟨⟨fun i => w (Sum.inl i), zf, fun i => hw0 _, hA, hzf0, ?_⟩, h1⟩
        apply mem_orth_of_proj_eq_zero
        rw [map_add, map_sum, map_sum]
        simp only [map_smul]
        rw [hzsum]
        exact hwsum
      · have hA0 : ∀ i, w (Sum.inl i) = 0 := by
          intro i
          by_contra hc
          exact hA ⟨i, hc⟩
        have hz0sum : (∑ i, w (Sum.inl i) • L.starProjection (A i)) = 0 := by
          simp [hA0]
        have hrelB : (∑ j : ↥B, w (Sum.inr j) • β j.1) ∈ Lᗮ := by
          apply mem_orth_of_proj_eq_zero
          rw [map_sum]
          simp only [map_smul]
          rw [← hwsum, hz0sum, zero_add]
        set Js : Finset ↥B := Finset.univ.filter (fun j => w (Sum.inr j) ≠ 0) with hJs
        have hJsne : Js.Nonempty := by
          rcases k0 with i | j
          · exact absurd (hA0 i) hk0
          · exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩⟩
        set J : Finset ι := Js.image Subtype.val with hJ
        have hJsub : J ⊆ B := by
          intro j hj
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hj
          exact j'.2
        have hJne : J.Nonempty := hJsne.image _
        have hcard : (B \ J).card < B.card := by
          have h1 : (J ∩ B).card = J.card := by
            congr 1
            ext x
            simp only [Finset.mem_inter]
            exact ⟨fun h => h.1, fun h => ⟨h, hJsub h⟩⟩
          rw [Finset.card_sdiff, h1]
          have hpos : 0 < J.card := Finset.card_pos.2 hJne
          have hle : J.card ≤ B.card := Finset.card_le_card hJsub
          omega
        have hrelJ : (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) ∈ Lᗮ := by
          have hsplit := hrelB
          rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ↥B))
            (p := fun j => w (Sum.inr j) ≠ 0)] at hsplit
          have hzero : (∑ j ∈ Finset.univ.filter (fun j : ↥B => ¬ (w (Sum.inr j) ≠ 0)),
              w (Sum.inr j) • β j.1) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [show w (Sum.inr j) = 0 from not_not.1 hj, zero_smul]
          rw [hzero, add_zero] at hsplit
          rw [← Finset.sum_coe_sort (Finset.univ.filter (fun j : ↥B => w (Sum.inr j) ≠ 0))
            (fun j => w (Sum.inr j) • β j.1)] at hsplit
          exact hsplit
        set M : Submodule ℝ E := Submodule.span ℝ (Set.range (fun j : ↥Js => β j.1.1)) with hM
        have horth : (L ⊓ Mᗮ)ᗮ = Lᗮ ⊔ M := by
          rw [← Submodule.orthogonal_orthogonal (Lᗮ ⊔ M), sup_orth,
            Submodule.orthogonal_orthogonal]
        have hcard' : (B \ J).card < n := hB ▸ hcard
        have ih' := ih (B \ J).card hcard' (L ⊓ Mᗮ) (B \ J) rfl
        rcases ih' with ⟨hP1', -⟩ | ⟨hP2', -⟩
        · obtain ⟨y, hyL', hyA, hyB⟩ := hP1'
          have hyL : y ∈ L := (Submodule.mem_inf.1 hyL').1
          have hyM : y ∈ Mᗮ := (Submodule.mem_inf.1 hyL').2
          have hyJ : ∀ j ∈ J, inner ℝ y (β j) = 0 := by
            intro j hj
            obtain ⟨j', hj'mem, rfl⟩ := Finset.mem_image.1 hj
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal _ y).1 hyM _
              (Submodule.subset_span (Set.mem_range_self (f := fun j : ↥Js => β j.1.1) ⟨j', hj'mem⟩))
          have hP1 : ∃ y ∈ L, (∀ i, inner ℝ y (A i) < 0) ∧ ∀ j ∈ B, inner ℝ y (β j) ≤ 0 := by
            refine ⟨y, hyL, hyA, fun j hj => ?_⟩
            by_cases hjb : j ∈ J
            · rw [hyJ j hjb]
            · exact hyB j (Finset.mem_sdiff.2 ⟨hj, hjb⟩)
          exact Or.inl ⟨hP1, fun h2 => hnot L B ⟨hP1, h2⟩⟩
        · obtain ⟨y, z, hy0, hyne, hz0, hzmem⟩ := hP2'
          have hS : (∑ i, y i • A i + ∑ j ∈ B \ J, z j • β j) ∈ Lᗮ ⊔ M := by
            rw [← horth]
            exact hzmem
          rw [Submodule.mem_sup] at hS
          obtain ⟨w1, hw1, m, hm, hwm⟩ := hS
          obtain ⟨d, hd⟩ : ∃ d : ↥Js → ℝ, ∑ j : ↥Js, d j • β j.1.1 = m := by
            rw [hM, Submodule.mem_span_range_iff_exists_fun] at hm
            exact hm
          set t : ℝ := (∑ j : ↥Js, max (d j / w (Sum.inr j.1)) 0) + 1 with ht
          have hwpos : ∀ j : ↥Js, 0 < w (Sum.inr j.1) := fun j =>
            lt_of_le_of_ne (hw0 _) (Ne.symm (Finset.mem_filter.1 j.2).2)
          have htge : ∀ j : ↥Js, d j ≤ t * w (Sum.inr j.1) := by
            intro j
            have h1 : max (d j / w (Sum.inr j.1)) 0 ≤
                ∑ j' : ↥Js, max (d j' / w (Sum.inr j'.1)) 0 :=
              Finset.single_le_sum (f := fun j' : ↥Js => max (d j' / w (Sum.inr j'.1)) 0)
                (fun i _ => le_max_right _ _) (Finset.mem_univ j)
            have h2 : d j / w (Sum.inr j.1) ≤ t := by
              rw [ht]
              have h3 : d j / w (Sum.inr j.1) ≤ max (d j / w (Sum.inr j.1)) 0 := le_max_left _ _
              linarith
            rwa [div_le_iff₀ (hwpos j)] at h2
          set zfinal : ι → ℝ := fun j => if h : j ∈ B then
            (if h' : (⟨j, h⟩ : ↥B) ∈ Js then t * w (Sum.inr ⟨j, h⟩) - d ⟨⟨j, h⟩, h'⟩ else z j) else 0
            with hzf2
          have hzfin0 : ∀ j ∈ B, 0 ≤ zfinal j := by
            intro j hj
            simp only [hzf2, dif_pos hj]
            by_cases h' : (⟨j, hj⟩ : ↥B) ∈ Js
            · rw [dif_pos h']
              have := htge ⟨⟨j, hj⟩, h'⟩
              linarith
            · rw [dif_neg h']
              exact hz0 j (Finset.mem_sdiff.2 ⟨hj, by
                intro hJ
                exact h' (by
                  obtain ⟨j', hj', hjv⟩ := Finset.mem_image.1 hJ
                  rw [show (⟨j, hj⟩ : ↥B) = j' from Subtype.ext hjv.symm]
                  exact hj')⟩)
          have hzsum : (∑ j ∈ B, zfinal j • β j) =
              (∑ j ∈ B \ J, z j • β j) +
                ∑ j : ↥Js, (t * w (Sum.inr j.1) - d j) • β j.1.1 := by
            have hBsplit : (∑ j ∈ B, zfinal j • β j) =
                (∑ j ∈ B \ J, zfinal j • β j) + ∑ j ∈ J, zfinal j • β j := by
              rw [Finset.sum_sdiff hJsub]
            have hoff : (∑ j ∈ B \ J, zfinal j • β j) = ∑ j ∈ B \ J, z j • β j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              obtain ⟨hjb, hjnJ⟩ := Finset.mem_sdiff.1 hj
              have hnotJs : ¬ ((⟨j, hjb⟩ : ↥B) ∈ Js) := by
                intro hmem
                exact hjnJ (by
                  rw [hJ]
                  exact Finset.mem_image.2 ⟨⟨j, hjb⟩, hmem, rfl⟩)
              simp only [hzf2, dif_pos hjb, dif_neg hnotJs]
            have hon : (∑ j ∈ J, zfinal j • β j) =
                ∑ j : ↥Js, (t * w (Sum.inr j.1) - d j) • β j.1.1 := by
              rw [hJ, Finset.sum_image (fun j₁ _ j₂ _ h => Subtype.val_injective h)]
              rw [← Finset.sum_coe_sort Js (fun j : ↥B => zfinal j.1 • β j.1)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hjb : j.1.1 ∈ B := j.1.2
              have hmem : (⟨j.1.1, hjb⟩ : ↥B) ∈ Js := by
                rw [show (⟨j.1.1, hjb⟩ : ↥B) = j.1 from Subtype.ext rfl]
                exact j.2
              have hzfj : zfinal j.1.1 = t * w (Sum.inr j.1) - d j := by
                simp only [hzf2, dif_pos hjb, dif_pos hmem]
              rw [hzfj]
            rw [hBsplit, hoff, hon]
          refine Or.inr ⟨⟨y, zfinal, hy0, hyne, hzfin0, ?_⟩, h1⟩
          rw [hzsum]
          have htr : t • (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) ∈ Lᗮ :=
            Lᗮ.smul_mem t hrelJ
          have hs1 : (∑ j : ↥Js, (t * w (Sum.inr j.1) - d j) • β j.1.1)
              = (∑ j : ↥Js, (t * w (Sum.inr j.1)) • β j.1.1) - ∑ j : ↥Js, d j • β j.1.1 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sub_smul]
          have hs2 : (∑ j : ↥Js, (t * w (Sum.inr j.1)) • β j.1.1)
              = t • (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_smul]
          rw [hs1, hs2, hd]
          have hgoal : (∑ i, y i • A i) + ((∑ j ∈ B \ J, z j • β j) +
              (t • (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) - m))
              = (w1 + m) + (t • (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) - m) := by
            rw [← add_assoc, ← hwm]
          rw [hgoal]
          have heq : (w1 + m) + (t • (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) - m)
              = w1 + t • (∑ j : ↥Js, w (Sum.inr j.1) • β j.1.1) := by abel
          rw [heq]
          exact Lᗮ.add_mem hw1 htr

/-- Motzkin's transposition theorem. -/
theorem motzkin_transposition {n a b c : ℕ} (ha : 0 < a)
    (A : Fin a → EuclideanSpace ℝ (Fin n)) (B : Fin b → EuclideanSpace ℝ (Fin n))
    (C : Fin c → EuclideanSpace ℝ (Fin n)) :
    Xor
      (∃ y : EuclideanSpace ℝ (Fin n),
        (∀ i, inner ℝ y (A i) < 0) ∧ (∀ i, inner ℝ y (B i) ≤ 0) ∧ ∀ i, inner ℝ y (C i) = 0)
      (∃ (z₁ : Fin a → ℝ) (z₂ : Fin b → ℝ) (z₃ : Fin c → ℝ),
        ∑ i, z₁ i • A i + ∑ i, z₂ i • B i + ∑ i, z₃ i • C i = 0 ∧
        (∀ i, 0 ≤ z₁ i) ∧ z₁ ≠ 0 ∧ ∀ i, 0 ≤ z₂ i) := by
  classical
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ (Set.range C))ᗮ
  have hLorth : Lᗮ = Submodule.span ℝ (Set.range C) := by
    dsimp only [L]
    exact Submodule.orthogonal_orthogonal _
  have hmemL : ∀ y : EuclideanSpace ℝ (Fin n), (∀ k, inner ℝ y (C k) = 0) → y ∈ L := by
    intro y hy
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hle : Submodule.span ℝ (Set.range C) ≤
        LinearMap.ker ((innerSL ℝ y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) := by
      rw [Submodule.span_le]
      rintro cc ⟨k, rfl⟩
      exact hy k
    have h2 : ((innerSL ℝ y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) u = 0 :=
      LinearMap.mem_ker.1 (hle hu)
    simpa [real_inner_comm] using h2
  have key := motzkin_affine (E := EuclideanSpace ℝ (Fin n)) ha A B L
    (Finset.univ : Finset (Fin b))
  have back : ∀ (z₁ : Fin a → ℝ) (z₂ : Fin b → ℝ), (∀ i, 0 ≤ z₁ i) → (∃ i, z₁ i ≠ 0) →
      (∀ i, 0 ≤ z₂ i) → (∑ i, z₁ i • A i + ∑ i, z₂ i • B i) ∈ Lᗮ →
      ∃ (z₁' : Fin a → ℝ) (z₂' : Fin b → ℝ) (z₃' : Fin c → ℝ),
        ∑ i, z₁' i • A i + ∑ i, z₂' i • B i + ∑ i, z₃' i • C i = 0 ∧
        (∀ i, 0 ≤ z₁' i) ∧ z₁' ≠ 0 ∧ ∀ i, 0 ≤ z₂' i := by
    intro z₁ z₂ h1 h2 h3 h4
    rw [hLorth] at h4
    rw [Submodule.mem_span_range_iff_exists_fun] at h4
    obtain ⟨cc, hcc⟩ := h4
    refine ⟨z₁, z₂, fun k => -cc k, ?_, h1, ?_, h3⟩
    · have hsum : (∑ i, (fun k => -cc k) i • C i) = -(∑ i, cc i • C i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [neg_smul]
      rw [hsum, hcc]
      abel
    · rintro hzero
      obtain ⟨i, hi⟩ := h2
      exact hi (by rw [hzero]; rfl)
  rcases key with ⟨hP1, -⟩ | ⟨hP2, -⟩
  · obtain ⟨y, hyL, hyA, hyB⟩ := hP1
    have hyC : ∀ k, inner ℝ y (C k) = 0 := by
      intro k
      have hk : C k ∈ Submodule.span ℝ (Set.range C) :=
        Submodule.subset_span (Set.mem_range_self k)
      have h := (Submodule.mem_orthogonal _ y).1 hyL _ hk
      rwa [real_inner_comm] at h
    refine Or.inl ⟨⟨y, hyA, fun i => hyB i (Finset.mem_univ i), hyC⟩, fun hP2t => ?_⟩
    obtain ⟨z₁, z₂, z₃, heq, h1, hz₁ne, h3⟩ := hP2t
    have hz₁ex : ∃ i, z₁ i ≠ 0 := by
      by_contra hall
      simp only [not_exists, ne_eq, not_not] at hall
      exact hz₁ne (funext hall)
    have hinner : inner ℝ y (∑ i, z₁ i • A i + ∑ i, z₂ i • B i) = 0 := by
      have hmem : (∑ i, z₁ i • A i + ∑ i, z₂ i • B i) ∈ Lᗮ := by
        have hneg : (∑ i, z₃ i • C i) ∈ Submodule.span ℝ (Set.range C) := by
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨z₃, rfl⟩
        have heq2 : ∑ i, z₁ i • A i + ∑ i, z₂ i • B i = -(∑ i, z₃ i • C i) := by
          rw [eq_neg_iff_add_eq_zero]
          exact heq
        rw [heq2, hLorth]
        exact (Submodule.span ℝ (Set.range C)).neg_mem hneg
      exact (Submodule.mem_orthogonal L _).1 hmem y hyL
    rw [inner_add_right, inner_sum, inner_sum] at hinner
    simp only [inner_smul_right] at hinner
    have hAsum : ∑ i, z₁ i * inner ℝ y (A i) < 0 := by
      obtain ⟨i0, hi0⟩ := hz₁ex
      have hsplit : ∑ i, z₁ i * inner ℝ y (A i) =
          ∑ i ∈ Finset.univ.erase i0, z₁ i * inner ℝ y (A i) + z₁ i0 * inner ℝ y (A i0) := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
      have hle : ∑ i ∈ Finset.univ.erase i0, z₁ i * inner ℝ y (A i) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h1 i) (le_of_lt (hyA i))
      have hlt : z₁ i0 * inner ℝ y (A i0) < 0 :=
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (h1 i0) (Ne.symm hi0)) (hyA i0)
      rw [hsplit]; linarith
    have hBsum : ∑ i, z₂ i * inner ℝ y (B i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h3 i) (hyB i (Finset.mem_univ i))
    linarith
  · obtain ⟨y, z, hy0, hyne, hz0, hzmem⟩ := hP2
    have hz0' : ∀ i, 0 ≤ z i := fun i => hz0 i (Finset.mem_univ i)
    refine Or.inr ⟨back y z hy0 hyne hz0' (by simpa using hzmem), fun hP1t => ?_⟩
    obtain ⟨y', hyA, hyB, hyC⟩ := hP1t
    have hyL : y' ∈ L := hmemL y' hyC
    have hinner : inner ℝ y' (∑ i, y i • A i + ∑ i, z i • B i) = 0 :=
      (Submodule.mem_orthogonal L _).1 (by simpa using hzmem) y' hyL
    rw [inner_add_right, inner_sum, inner_sum] at hinner
    simp only [inner_smul_right] at hinner
    have hAsum : ∑ i, y i * inner ℝ y' (A i) < 0 := by
      obtain ⟨i0, hi0⟩ := hyne
      have hsplit : ∑ i, y i * inner ℝ y' (A i) =
          ∑ i ∈ Finset.univ.erase i0, y i * inner ℝ y' (A i) + y i0 * inner ℝ y' (A i0) := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
      have hle : ∑ i ∈ Finset.univ.erase i0, y i * inner ℝ y' (A i) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy0 i) (le_of_lt (hyA i))
      have hlt : y i0 * inner ℝ y' (A i0) < 0 :=
        mul_neg_of_pos_of_neg (lt_of_le_of_ne (hy0 i0) (Ne.symm hi0)) (hyA i0)
      rw [hsplit]; linarith
    have hBsum : ∑ i, z i * inner ℝ y' (B i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hz0 i (Finset.mem_univ i)) (hyB i)
    linarith

end Main

end MangasarianFJ.GenFJ


theorem solution {n a b c : ℕ} (ha : 0 < a)
    (A : Fin a → EuclideanSpace ℝ (Fin n)) (B : Fin b → EuclideanSpace ℝ (Fin n))
    (C : Fin c → EuclideanSpace ℝ (Fin n)) :
    Xor
      (∃ y : EuclideanSpace ℝ (Fin n),
        (∀ i, inner ℝ y (A i) < 0) ∧ (∀ i, inner ℝ y (B i) ≤ 0) ∧ ∀ i, inner ℝ y (C i) = 0)
      (∃ (z₁ : Fin a → ℝ) (z₂ : Fin b → ℝ) (z₃ : Fin c → ℝ),
        ∑ i, z₁ i • A i + ∑ i, z₂ i • B i + ∑ i, z₃ i • C i = 0 ∧
        (∀ i, 0 ≤ z₁ i) ∧ z₁ ≠ 0 ∧ ∀ i, 0 ≤ z₂ i) :=
  MangasarianFJ.GenFJ.motzkin_transposition ha A B C
