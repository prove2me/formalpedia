-- Prove2me | solution 1 for LeastMajorized.lemma_15_submodular_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:13:08.795094+00:00
-- url     : https://prove2.me/submissions/d437b9aa-7186-4343-8b43-7c240efad642

import Mathlib
import Definitions.hex_99.hex_70.Def_LeastMajorized_IsSubmodular
import Definitions.hex_6f.hex_9e.Def_LeastMajorized_subPolyhedron
import Definitions.hex_63.hex_eb.Def_LeastMajorized_basePolyhedron
import Definitions.hex_db.hex_b0.Def_LeastMajorized_maxSetFn

open LeastMajorized

open Classical in
theorem greedy_ext {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : IsSubmodular f) (z : Fin n → ℝ) (hz : z ∈ Set.extremePoints ℝ (basePolyhedron f)) :
    ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
      z (π k) = f ((Finset.univ.filter (fun j : Fin n => j ≤ k)).image π) -
        f ((Finset.univ.filter (fun j : Fin n => j < k)).image π) := by
  obtain ⟨⟨hzP, hzN⟩, hzext⟩ := hz
  have hzP' : ∀ A : Finset (Fin n), ∑ i ∈ A, z i ≤ f A := hzP
  -- tight sets
  let tight : Finset (Fin n) → Prop := fun A => ∑ i ∈ A, z i = f A
  have tight_univ : tight Finset.univ := hzN
  have tight_empty : tight ∅ := by simp [tight, hf.1]
  have tight_ui : ∀ A B, tight A → tight B → tight (A ∪ B) ∧ tight (A ∩ B) := by
    intro A B hA hB
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := z)
    have h2 := hf.2 A B
    have h3 := hzP' (A ∪ B)
    have h4 := hzP' (A ∩ B)
    simp only [tight] at hA hB ⊢
    constructor <;> linarith
  have tight_biUnion : ∀ (g : Fin n → Finset (Fin n)), (∀ j, tight (g j)) →
      ∀ s : Finset (Fin n), tight (s.biUnion g) := by
    intro g hg s
    induction s using Finset.induction_on with
    | empty => simpa using tight_empty
    | insert a s _ ih =>
      rw [Finset.biUnion_insert]
      exact (tight_ui _ _ (hg a) ih).1
  -- minimal tight set containing i
  have hex : ∀ i : Fin n, ∃ D : Finset (Fin n), tight D ∧ i ∈ D ∧
      ∀ A, tight A → i ∈ A → D ⊆ A := by
    intro i
    obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun A : Finset (Fin n) => tight A ∧ i ∈ A)) Finset.card
      ⟨Finset.univ, by simp [tight_univ]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD hmin
    refine ⟨D, hD.1, hD.2, ?_⟩
    intro A hA hiA
    have hDA := (tight_ui D A hD.1 hA).2
    have hc := hmin (D ∩ A) ⟨hDA, Finset.mem_inter.mpr ⟨hD.2, hiA⟩⟩
    have heq : D ∩ A = D := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
    rw [← heq]; exact Finset.inter_subset_right
  choose D hDt hDi hDmin using hex
  -- slack
  have hslack : ∃ ε : ℝ, 0 < ε ∧ ∀ A, ¬ tight A → ∑ i ∈ A, z i + ε ≤ f A := by
    by_cases hT : (Finset.univ.filter (fun A : Finset (Fin n) => ¬ tight A)).Nonempty
    · obtain ⟨A0, hA0, hmin⟩ := Finset.exists_min_image _ (fun A => f A - ∑ i ∈ A, z i) hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA0 hmin
      refine ⟨f A0 - ∑ i ∈ A0, z i, ?_, ?_⟩
      · have := hzP' A0
        have hne : ∑ i ∈ A0, z i ≠ f A0 := hA0
        have := lt_of_le_of_ne this hne
        linarith
      · intro A hA; have := hmin A hA; linarith
    · refine ⟨1, one_pos, ?_⟩
      intro A hA
      exact absurd ⟨A, by simp [hA]⟩ hT
  obtain ⟨ε, hε, hsl⟩ := hslack
  -- perturbation
  have hpert : ∀ i j, i ≠ j → j ∈ D i →
      (z + (Pi.single i ε - Pi.single j ε)) ∈ basePolyhedron f := by
    intro i j hij hjD
    have hsum : ∀ A : Finset (Fin n),
        ∑ m ∈ A, (z + ((Pi.single i ε : Fin n → ℝ) - Pi.single j ε) : Fin n → ℝ) m =
        ∑ m ∈ A, z m + ((if i ∈ A then ε else 0) - (if j ∈ A then ε else 0)) := by
      intro A
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_pi_single']
    refine ⟨?_, ?_⟩
    · intro A
      rw [hsum A]
      by_cases hA : tight A
      · by_cases hiA : i ∈ A
        · have : j ∈ A := hDmin i A hA hiA hjD
          simp [hiA, this]; exact hzP' A
        · simp only [hiA, if_false]
          have := hzP' A
          split_ifs <;> linarith
      · have := hsl A hA
        split_ifs <;> linarith
    · rw [hsum, hzN]; simp
  have hanti : ∀ i j, i ≠ j → j ∈ D i → i ∉ D j := by
    intro i j hij hjD hiD
    have h1 := hpert i j hij hjD
    have h2 := hpert j i (Ne.symm hij) hiD
    have hseg : z ∈ openSegment ℝ (z + (Pi.single i ε - Pi.single j ε))
        (z + (Pi.single j ε - Pi.single i ε)) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext m
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have := hzext h1 h2 hseg
    have h3 := congrFun this i
    simp [Pi.single_apply, Ne.symm hij] at h3
    linarith
  have hcard : ∀ i j, j ∈ D i → j ≠ i → (D j).card < (D i).card := by
    intro i j hjD hji
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hDmin j (D i) (hDt i) hjD, ?_⟩
    intro heq
    exact hanti i j (Ne.symm hji) hjD (heq ▸ hDi i)
  -- sort
  let c : Fin n → ℕ := fun i => (D i).card
  let π := Tuple.sort c
  have hmono : Monotone (c ∘ π) := Tuple.monotone_sort c
  refine ⟨π, ?_⟩
  have hdown : ∀ S : Finset (Fin n), (∀ j j', j ∈ S → j' ≤ j → j' ∈ S) →
      S.image π = S.biUnion (fun j => D (π j)) := by
    intro S hS
    ext m
    simp only [Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hDi _⟩
    · rintro ⟨j, hj, hm⟩
      refine ⟨π.symm m, ?_, by simp⟩
      by_cases hmj : m = π j
      · rw [hmj]; simpa using hj
      · have hlt := hcard (π j) m hm hmj
        apply hS j _ hj
        by_contra hcon
        push Not at hcon
        have := hmono hcon.le
        simp only [Function.comp, c, Equiv.apply_symm_apply] at this
        omega
  have htP : ∀ S : Finset (Fin n), (∀ j j', j ∈ S → j' ≤ j → j' ∈ S) → tight (S.image π) := by
    intro S hS
    rw [hdown S hS]
    exact tight_biUnion _ (fun j => hDt (π j)) S
  intro k
  have hle := htP (Finset.univ.filter (fun j : Fin n => j ≤ k))
    (by intro j j' hj hj'; simp at hj ⊢; exact le_trans hj' hj)
  have hlt := htP (Finset.univ.filter (fun j : Fin n => j < k))
    (by intro j j' hj hj'; simp at hj ⊢; exact lt_of_le_of_lt hj' hj)
  simp only [tight] at hle hlt
  rw [← hle, ← hlt]
  have hins : Finset.univ.filter (fun j : Fin n => j ≤ k) =
      insert k (Finset.univ.filter (fun j : Fin n => j < k)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [hins, Finset.image_insert, Finset.sum_insert]
  · ring
  · simp

theorem solution {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : IsClosed C) (hCb : Bornology.IsBounded C)
    (hnest : ∀ π : Equiv.Perm (Fin n), ∃ xs ∈ C, ∀ x ∈ C, ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x (π i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), xs (π i)) :
    IsSubmodular (maxSetFn C) ∧
      basePolyhedron (maxSetFn C) ⊆ convexHull ℝ C ∧
      convexHull ℝ C ⊆ subPolyhedron (maxSetFn C) := by
  classical
  obtain ⟨x0, hx0, _⟩ := hnest (Equiv.refl _)
  obtain ⟨R, hR⟩ := hCb.exists_norm_le
  have hbdd : ∀ A : Finset (Fin n), BddAbove ((fun x : Fin n → ℝ => ∑ i ∈ A, x i) '' C) := by
    intro A
    refine ⟨∑ i ∈ A, R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    have h1 := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (x i), hR x hx]
  have hle : ∀ x ∈ C, ∀ A, ∑ i ∈ A, x i ≤ maxSetFn C A :=
    fun x hx A => le_csSup (hbdd A) ⟨x, hx, rfl⟩
  have heq : ∀ xs ∈ C, ∀ A : Finset (Fin n), (∀ x ∈ C, ∑ i ∈ A, x i ≤ ∑ i ∈ A, xs i) →
      maxSetFn C A = ∑ i ∈ A, xs i := by
    intro xs hxs A h
    apply IsGreatest.csSup_eq
    exact ⟨⟨xs, hxs, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  have hG : ∀ π : Equiv.Perm (Fin n), ∃ xs ∈ C, ∀ S : Finset (Fin n),
      (∀ j j', j ∈ S → j' ≤ j → j' ∈ S) → ∀ x ∈ C,
        ∑ i ∈ S.image π, x i ≤ ∑ i ∈ S.image π, xs i := by
    intro π
    obtain ⟨xs, hxs, h⟩ := hnest π
    refine ⟨xs, hxs, ?_⟩
    intro S hS x hx
    rw [Finset.sum_image (fun a _ b _ hab => π.injective hab),
      Finset.sum_image (fun a _ b _ hab => π.injective hab)]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS' : S = Finset.univ.filter (fun i => i ≤ S.max' hSne) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; exact S.le_max' j hj
        · intro hj; exact hS _ _ (S.max'_mem hSne) hj
      rw [hS']; exact h x hx _
  have hsub : IsSubmodular (maxSetFn C) := by
    refine ⟨?_, ?_⟩
    · have := heq x0 hx0 ∅ (by intro x _; simp)
      simpa using this
    · intro A B
      let g : Fin n → ℕ := fun i =>
        if i ∈ A ∩ B then 0 else if i ∈ A then 1 else if i ∈ B then 2 else 3
      let π := Tuple.sort g
      have hmono : Monotone (g ∘ π) := Tuple.monotone_sort g
      obtain ⟨xs, hxs, h⟩ := hG π
      have hT : ∀ t : ℕ, maxSetFn C (Finset.univ.filter (fun i => g i ≤ t)) =
          ∑ i ∈ Finset.univ.filter (fun i => g i ≤ t), xs i := by
        intro t
        have hset : (Finset.univ.filter (fun j => g (π j) ≤ t)).image π =
            Finset.univ.filter (fun i => g i ≤ t) := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hm; exact ⟨π.symm m, by simpa using hm, by simp⟩
        rw [← hset]
        apply heq xs hxs
        apply h
        intro j j' hj hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact le_trans (hmono hj') hj
      have e0 : Finset.univ.filter (fun i => g i ≤ 0) = A ∩ B := by
        ext i; simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]
      have e1 : Finset.univ.filter (fun i => g i ≤ 1) = A := by
        ext i; simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]
      have e2 : Finset.univ.filter (fun i => g i ≤ 2) = A ∪ B := by
        ext i; simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_union]
        by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb]
      have h0 := hT 0
      have h1 := hT 1
      have h2 := hT 2
      rw [e0] at h0
      rw [e1] at h1
      rw [e2] at h2
      have hB := hle xs hxs B
      have hsu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := xs)
      linarith
  set f := maxSetFn C with hfdef
  have hconvP : Convex ℝ (subPolyhedron f) := by
    intro x hx y hy a b ha hb hab A
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i ∈ A, x i ≤ f A := hx A
    have h2 : ∑ i ∈ A, y i ≤ f A := hy A
    have : f A = a * f A + b * f A := by rw [← add_mul, hab, one_mul]
    nlinarith
  refine ⟨hsub, ?_, convexHull_min (fun x hx A => hle x hx A) hconvP⟩
  -- B(f) ⊆ co(C)
  choose xsF hxsF hxsS using hG
  have hext : (basePolyhedron f).extremePoints ℝ ⊆ Set.range xsF := by
    intro z hz
    obtain ⟨π, hπ⟩ := greedy_ext f hsub z hz
    refine ⟨π, ?_⟩
    funext m
    obtain ⟨k, rfl⟩ := π.surjective m
    rw [hπ k]
    rw [heq _ (hxsF π) _ (hxsS π _ (by
          intro j j' hj hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact le_trans hj' hj)),
      heq _ (hxsF π) _ (hxsS π _ (by
          intro j j' hj hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_le_of_lt hj' hj))]
    have hins : Finset.univ.filter (fun j : Fin n => j ≤ k) =
        insert k (Finset.univ.filter (fun j : Fin n => j < k)) := by
      ext j; simp [le_iff_lt_or_eq, or_comm]
    rw [hins, Finset.image_insert, Finset.sum_insert]
    · ring
    · simp
  have hfin : ((basePolyhedron f).extremePoints ℝ).Finite := (Set.finite_range xsF).subset hext
  have hclosed : IsClosed (basePolyhedron f) := by
    have : basePolyhedron f = (⋂ A : Finset (Fin n), {x : Fin n → ℝ | ∑ i ∈ A, x i ≤ f A}) ∩
        {x | ∑ i, x i = f Finset.univ} := by
      ext x; simp [basePolyhedron, subPolyhedron]
    rw [this]
    exact (isClosed_iInter fun A => isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hcomp : IsCompact (basePolyhedron f) := by
    apply (isCompact_Icc (a := fun i => f Finset.univ - f (Finset.univ.erase i))
      (b := fun i => f {i})).of_isClosed_subset hclosed
    intro x hx
    obtain ⟨hxP, hxN⟩ := hx
    have hxP' : ∀ A : Finset (Fin n), ∑ i ∈ A, x i ≤ f A := hxP
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := hxP' (Finset.univ.erase i)
      have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
      simp only
      linarith
    · have := hxP' {i}
      simpa using this
  have hconvB : Convex ℝ (basePolyhedron f) := by
    intro x hx y hy a b ha hb hab
    refine ⟨hconvP hx.1 hy.1 ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2, hy.2, ← add_mul, hab, one_mul]
  have hKM := closure_convexHull_extremePoints hcomp hconvB
  rw [(hfin.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at hKM
  rw [← hKM]
  exact convexHull_mono (hext.trans (Set.range_subset_iff.mpr hxsF))
