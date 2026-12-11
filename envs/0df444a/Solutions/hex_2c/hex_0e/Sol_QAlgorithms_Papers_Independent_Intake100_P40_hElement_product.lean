-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P40.hElement_product
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:58:15.363263+00:00
-- url     : https://prove2.me/submissions/3dc3206a-440a-49ae-87c9-fe9dc8725934

import Definitions.hex_f4.hex_b0.Def_QAlgorithms_Papers_Independent_Intake100_P40

noncomputable section

open scoped BigOperators

namespace QAlgorithms.Papers.Independent.Intake100.P40

attribute [local instance] Classical.propDecidable

theorem gradedX_commute85 (R : Type*) [CommRing R] (l d : ℕ) (i j : Fin d) :
    Commute (gradedX R l d i) (gradedX R l d j) := by
  have h := RingQuot.mkAlgHom_rel R (GradedRel.commute (R := R) (l := l) (d := d) i j)
  rw [Commute, SemiconjBy]
  simpa only [gradedX, gradedMap, map_mul] using h

theorem gradedX_pow_eq_zero85 (R : Type*) [CommRing R] (l d : ℕ) (i : Fin d) :
    gradedX R l d i ^ l = 0 := by
  have h := RingQuot.mkAlgHom_rel R (GradedRel.truncate (R := R) (l := l) (d := d) i)
  simpa only [gradedX, gradedMap, map_pow, map_zero] using h

theorem list_prod_merge85 {A ι : Type*} [Monoid A] (x : ι → A) (L : List ι)
    (h : ∀ i ∈ L, ∀ j ∈ L, Commute (x i) (x j)) (e f : ι → ℕ) :
    (L.map fun i => x i ^ e i).prod * (L.map fun i => x i ^ f i).prod =
      (L.map fun i => x i ^ (e i + f i)).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hmem : ∀ i ∈ t, ∀ j ∈ t, Commute (x i) (x j) := by
      intro i hi j hj
      exact h i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj)
    have hpa : ∀ i ∈ t, Commute (x a) (x i) := fun i hi =>
      h a (by simp) i (List.mem_cons_of_mem a hi)
    have hcof : ∀ (g : ι → ℕ) (L : List ι), L ⊆ t →
        Commute (x a) ((L.map fun i => x i ^ g i).prod) := by
      intro g L hL
      induction L with
      | nil => simp [Commute, SemiconjBy]
      | cons b u ihu =>
        simp only [List.map_cons, List.prod_cons]
        have hb : b ∈ t := hL (by simp)
        have hu : u ⊆ t := fun i hi => hL (List.mem_cons_of_mem b hi)
        exact ((hpa b hb).pow_right (g b)).mul_right (ihu hu)
    have h2 : Commute (x a ^ f a) ((t.map fun i => x i ^ e i).prod) :=
      (hcof e t (fun i hi => hi)).pow_left _
    calc x a ^ e a * (t.map fun i => x i ^ e i).prod * (x a ^ f a * (t.map fun i => x i ^ f i).prod)
        = x a ^ e a * x a ^ f a * ((t.map fun i => x i ^ e i).prod * (t.map fun i => x i ^ f i).prod) := by
          rw [h2.mul_mul_mul_comm, mul_assoc]
    _ = x a ^ (e a + f a) * ((t.map fun i => x i ^ e i).prod * (t.map fun i => x i ^ f i).prod) := by
          rw [← pow_add]
    _ = x a ^ (e a + f a) * (t.map fun i => x i ^ (e i + f i)).prod := by rw [ih hmem]

theorem orderedMonomial_mul85 (R : Type*) [CommRing R] (l d : ℕ) (e f : Fin d → ℕ) :
    orderedMonomial (gradedX R l d) e * orderedMonomial (gradedX R l d) f =
      orderedMonomial (gradedX R l d) (fun i => e i + f i) := by
  have key : ∀ g : Fin d → ℕ,
      orderedMonomial (gradedX R l d) g =
        ((List.finRange d).map fun i => gradedX R l d i ^ g i).prod := by
    intro g
    rw [orderedMonomial, List.ofFn_eq_map]
  rw [key e, key f, key (fun i => e i + f i)]
  exact list_prod_merge85 (gradedX R l d) (List.finRange d)
    (fun i _ j _ => gradedX_commute85 R l d i j) e f

-- THE target
theorem hElement_product (R : Type*) [CommRing R] (l d : ℕ) (hl : 0 < l)
    (I J : Finset (Fin d)) (hIJ : 0 < (I ∩ J).card) (r s : ℕ) :
    hElement R l d I r * hElement R l d J s =
      ((l : R) ^ ((I ∩ J).card - 1)) •
        hElement R l d (I ∪ J) (r + s + ((I ∩ J).card - 1) * (l - 1)) := by
  classical
  set c := (I ∩ J).card with hc
  set U := I ∪ J with hU
  set A := I \ J with hA
  set B := I ∩ J with hB
  set Cc := J \ I with hCc
  have hU' : U = A ∪ B ∪ Cc := by
    rw [hU, hA, hB, hCc]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdisjAC : Disjoint (A ∪ B) Cc := by
    rw [hA, hB, hCc, Finset.disjoint_iff_inter_eq_empty]
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisjAB : Disjoint A B := by
    rw [hA, hB, Finset.disjoint_iff_inter_eq_empty]
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hcardU : U.card = A.card + B.card + Cc.card := by
    rw [hU', Finset.card_union_of_disjoint hdisjAC, Finset.card_union_of_disjoint hdisjAB]
  have hcardI : I.card = A.card + B.card := by
    have h1 : I = A ∪ B := by
      rw [hA, hB]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [h1]
    exact Finset.card_union_of_disjoint hdisjAB
  have hcardJ : J.card = B.card + Cc.card := by
    have h1 : J = B ∪ Cc := by
      rw [hCc, hB]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisjBC : Disjoint B Cc := by
      rw [hB, hCc, Finset.disjoint_iff_inter_eq_empty]
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [h1]; exact Finset.card_union_of_disjoint hdisjBC
  -- membership characterizations
  have memA : ∀ i : Fin d, i ∈ A ↔ i ∈ I ∧ i ∉ J := by
    intro i; rw [hA]; simp only [Finset.mem_sdiff]
  have memB : ∀ i : Fin d, i ∈ B ↔ i ∈ I ∧ i ∈ J := by
    intro i; rw [hB]; simp only [Finset.mem_inter]
  have memC : ∀ i : Fin d, i ∈ Cc ↔ i ∈ J ∧ i ∉ I := by
    intro i; rw [hCc]; simp only [Finset.mem_sdiff]
  have memU : ∀ i : Fin d, i ∈ U ↔ i ∈ A ∨ i ∈ B ∨ i ∈ Cc := by
    intro i; rw [hU]
    constructor
    · intro hi
      rw [Finset.mem_union] at hi
      rcases hi with hi | hi
      · by_cases hj : i ∈ J
        · exact Or.inr (Or.inl ((memB i).mpr ⟨hi, hj⟩))
        · exact Or.inl ((memA i).mpr ⟨hi, hj⟩)
      · by_cases hi' : i ∈ I
        · exact Or.inr (Or.inl ((memB i).mpr ⟨hi', hi⟩))
        · exact Or.inr (Or.inr ((memC i).mpr ⟨hi, hi'⟩))
    · intro hi
      rcases hi with hi | hi | hi
      · exact Finset.mem_union_left _ ((memA i).mp hi).1
      · exact Finset.mem_union_left _ ((memB i).mp hi).1
      · exact Finset.mem_union_right _ ((memC i).mp hi).1
  -- Finset partitions for sum arithmetic
  have sumI_split : ∀ g : Fin d → ℕ, ∑ i ∈ I, g i = ∑ i ∈ A, g i + ∑ i ∈ B, g i := by
    intro g
    have h1 : I = A ∪ B := by
      rw [hA, hB]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [h1, Finset.sum_union hdisjAB]
  have sumJ_split : ∀ g : Fin d → ℕ, ∑ i ∈ J, g i = ∑ i ∈ B, g i + ∑ i ∈ Cc, g i := by
    intro g
    have h1 : J = B ∪ Cc := by
      rw [hCc, hB]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisjBC : Disjoint B Cc := by
      rw [hB, hCc, Finset.disjoint_iff_inter_eq_empty]
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [h1, Finset.sum_union hdisjBC]
  have sumU_split : ∀ g : Fin d → ℕ, ∑ i ∈ U, g i = ∑ i ∈ A, g i + ∑ i ∈ B, g i + ∑ i ∈ Cc, g i := by
    intro g
    rw [hU', Finset.sum_union hdisjAC, Finset.sum_union hdisjAB, add_assoc]
  -- The three fibers
  set FI := (Finset.univ : Finset (Fin d → Fin l)).filter
      (fun e => (∀ i, i ∉ I → (e i).val = 0) ∧
        ∑ i ∈ I, (e i).val = (I.card - 1) * (l - 1) + r) with hFI
  set FJ := (Finset.univ : Finset (Fin d → Fin l)).filter
      (fun f => (∀ i, i ∉ J → (f i).val = 0) ∧
        ∑ i ∈ J, (f i).val = (J.card - 1) * (l - 1) + s) with hFJ
  set FUall := (Finset.univ : Finset (Fin d → Fin l)).filter
      (fun a => (∀ i, i ∉ U → (a i).val = 0) ∧
        ∑ i ∈ U, (a i).val = (U.card - 1) * (l - 1) + (s + r + (c - 1) * (l - 1))) with hFUall
  set FU := FUall.image (fun a i => (a i).val) with hFU
  have hEL : hElement R l d I r = ∑ e ∈ FI, orderedMonomial (gradedX R l d) (fun i => (e i).val) := rfl
  have hER : hElement R l d J s = ∑ f ∈ FJ, orderedMonomial (gradedX R l d) (fun i => (f i).val) := rfl
  have hEU : hElement R l d U (r + s + (c - 1) * (l - 1)) =
      ∑ g ∈ FU, orderedMonomial (gradedX R l d) g := by
    rw [hElement]
    -- rewrite target index: (U.card-1)*(l-1) + (r+s+(c-1)*(l-1)) = (U.card-1)*(l-1) + (s+r+(c-1)*(l-1))
    have hidx : (U.card - 1) * (l - 1) + (r + s + (c - 1) * (l - 1)) =
        (U.card - 1) * (l - 1) + (s + r + (c - 1) * (l - 1)) := by ring
    rw [hidx]
    -- now both sides are sums over functions Fin d -> Fin l / image with same summand after Fin.val
    have hinj : ∀ a ∈ FUall, ∀ b ∈ FUall,
        (fun i => (a i).val) = (fun i => (b i).val) → a = b := by
      intro a _ b _ hab
      funext i
      have hxi := congrFun hab i
      exact Fin.val_injective hxi
    rw [hFU, Finset.sum_image hinj]
  -- ===== card positivity =====
  have hBpos : 0 < B.card := by rw [← hc]; exact hIJ
  have hIpos : 0 < I.card := by
    have hsub : B ⊆ I := by rw [hB]; exact Finset.inter_subset_left
    exact lt_of_lt_of_le hBpos (Finset.card_le_card hsub)
  have hJpos : 0 < J.card := by
    have hsub : B ⊆ J := by rw [hB]; exact Finset.inter_subset_right
    exact lt_of_lt_of_le hBpos (Finset.card_le_card hsub)
  have hUpos : 0 < U.card := by
    have hsub : I ⊆ U := by rw [hU]; exact Finset.subset_union_left
    exact lt_of_lt_of_le hIpos (Finset.card_le_card hsub)
  have hcardIJU : I.card + J.card = U.card + c := by
    have h := Finset.card_union_add_card_inter I J
    omega
  -- ===== truncation =====
  have hmono_zero : ∀ e f : Fin d → Fin l, (∃ i, (e i).val + (f i).val ≥ l) →
      orderedMonomial (gradedX R l d) (fun i => (e i).val + (f i).val) = 0 := by
    intro e f ⟨i, hi⟩
    rw [orderedMonomial]
    rw [show (List.ofFn fun i => gradedX R l d i ^ ((e i).val + (f i).val)) =
        (List.finRange d).map (fun i => gradedX R l d i ^ ((e i).val + (f i).val)) from List.ofFn_eq_map]
    have hxi : gradedX R l d i ^ ((e i).val + (f i).val) = 0 := by
      have hpow : gradedX R l d i ^ l = 0 := gradedX_pow_eq_zero85 R l d i
      obtain ⟨k, hk⟩ : ∃ k, (e i).val + (f i).val = l + k := ⟨(e i).val + (f i).val - l, by omega⟩
      rw [hk, pow_add, hpow, zero_mul]
    have hmem : (0 : GradedAlgebra R l d) ∈
        (List.finRange d).map (fun i => gradedX R l d i ^ ((e i).val + (f i).val)) := by
      rw [List.mem_map]
      exact ⟨i, List.mem_finRange i, hxi⟩
    exact List.prod_eq_zero hmem
  -- ===== expansion =====
  have hexp : hElement R l d I r * hElement R l d J s =
      ∑ p ∈ FI ×ˢ FJ, orderedMonomial (gradedX R l d) (fun i => (p.1 i).val + (p.2 i).val) := by
    rw [hEL, hER, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    rintro ⟨e, f⟩ _
    exact orderedMonomial_mul85 R l d _ _
  -- ===== combined exponent lands in FUall (before truncation) =====
  have hsupp : ∀ e f : Fin d → Fin l, e ∈ FI → f ∈ FJ →
      (∀ i, i ∉ U → (e i).val + (f i).val = 0) ∧
      (∑ i ∈ U, ((e i).val + (f i).val)) =
        (U.card - 1) * (l - 1) + (s + r + (c - 1) * (l - 1)) := by
    intro e f he hf
    rw [hFI, Finset.mem_filter] at he
    rw [hFJ, Finset.mem_filter] at hf
    obtain ⟨_, he0, he1⟩ := he
    obtain ⟨_, hf0, hf1⟩ := hf
    constructor
    · intro i hi
      rw [hU, Finset.mem_union] at hi
      push Not at hi
      rw [he0 i hi.1, hf0 i hi.2, add_zero]
    · have hsubI : I ⊆ U := by rw [hU]; exact Finset.subset_union_left
      have hsubJ : J ⊆ U := by rw [hU]; exact Finset.subset_union_right
      have hsum_e : ∑ i ∈ U, (e i).val = ∑ i ∈ I, (e i).val :=
        (Finset.sum_subset hsubI (fun i _ hiI => he0 i hiI)).symm
      have hsum_f : ∑ i ∈ U, (f i).val = ∑ i ∈ J, (f i).val :=
        (Finset.sum_subset hsubJ (fun i _ hiJ => hf0 i hiJ)).symm
      rw [Finset.sum_add_distrib, hsum_e, hsum_f, he1, hf1]
      -- card arithmetic: ((I.card-1)+(J.card-1))*(l-1) + (r+s) = (U.card-1)*(l-1) + (s+r+(c-1)*(l-1))
      have h1 : I.card = (I.card - 1) + 1 := by omega
      have h2 : J.card = (J.card - 1) + 1 := by omega
      have h3 : U.card = (U.card - 1) + 1 := by omega
      have h4 : c = (c - 1) + 1 := by omega
      have hcard2 : (I.card - 1) + (J.card - 1) = (U.card - 1) + (c - 1) := by omega
      have hcard' : ((I.card - 1) + (J.card - 1)) * (l - 1) = ((U.card - 1) + (c - 1)) * (l - 1) :=
        congrArg (· * (l - 1)) hcard2
      have e1 : ((I.card - 1) + (J.card - 1)) * (l - 1) =
          (I.card - 1) * (l - 1) + (J.card - 1) * (l - 1) := by ring
      have e2 : ((U.card - 1) + (c - 1)) * (l - 1) =
          (U.card - 1) * (l - 1) + (c - 1) * (l - 1) := by ring
      rw [e1, e2] at hcard'
      omega
  -- ===== vacuous case (l ≥ 2): needed total exceeds max =====
  -- needed = (U.card-1)*(l-1) + (s+r+(c-1)*(l-1)); max = U.card*(l-1).
  -- needed - max = (c-2)*(l-1) + r + s (valid when c ≥ 2 or as integers).
  have hFUempty_of_gt : (2 ≤ c) → ((c - 2) * (l - 1) + r + s > 0) → FUall = ∅ := by
    intro hc2 hgt
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [hFUall, Finset.mem_filter] at ha
      obtain ⟨_, _, hsum⟩ := ha
      have hle : ∑ i ∈ U, (a i).val ≤ U.card * (l - 1) := by
        calc ∑ i ∈ U, (a i).val ≤ ∑ i ∈ U, (l - 1) := by
              apply Finset.sum_le_sum
              intro i _
              have := (a i).isLt
              omega
        _ = U.card * (l - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      obtain ⟨u, hu⟩ : ∃ u, U.card = u + 1 := ⟨U.card - 1, by omega⟩
      obtain ⟨cc, hcc⟩ : ∃ cc, c = cc + 2 := ⟨c - 2, by omega⟩
      rw [hu] at hsum hle
      rw [hcc] at hsum
      simp only [Nat.add_sub_cancel] at hsum hle
      -- hsum : sum = u*(l-1) + (s+r+(cc+1)*(l-1)); hle : sum ≤ (u+1)*(l-1)
      have e1 : (u + 1) * (l - 1) = u * (l - 1) + (l - 1) := by ring
      have e2 : (cc + 1) * (l - 1) = cc * (l - 1) + (l - 1) := by ring
      rw [e1] at hle
      -- hgt
      have hgt' : (cc + 2 - 2) * (l - 1) + r + s > 0 := by rwa [hcc] at hgt
      simp only [Nat.add_sub_cancel] at hgt'
      -- from hsum, hle: u*(l-1)+(s+r+(cc+1)*(l-1)) <= u*(l-1)+(l-1) => s+r+cc*(l-1) <= 0 contradiction with hgt'
      have e2' : (cc + 2 - 1) * (l - 1) = cc * (l - 1) + (l - 1) := by
        have : (cc + 2 - 1) = cc + 1 := rfl
        rw [this]; exact e2
      rw [e2'] at hsum
      omega
  -- ===== grouping: LHS sum over pairs = sum over g in FU of (count) • monomial g =====
  -- Work with the image map Φ(e,f)_i = (e i).val + (f i).val, valued in Fin d → ℕ.
  -- Truncated pairs contribute 0. Non-truncated pairs land in FU (image of FUall).
  have hmemFU : ∀ e f : Fin d → Fin l, e ∈ FI → f ∈ FJ →
      (∀ i, (e i).val + (f i).val < l) →
      (fun i => (e i).val + (f i).val) ∈ FU := by
    intro e f he hf hlt
    obtain ⟨hsupp0, hsum0⟩ := hsupp e f he hf
    -- the combined Fin l function
    set a : Fin d → Fin l := fun i => ⟨(e i).val + (f i).val, hlt i⟩ with ha
    have haU : a ∈ FUall := by
      rw [hFUall, Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ?_, ?_⟩
      · intro i hi
        show (a i).val = 0
        rw [ha]
        exact hsupp0 i hi
      · exact hsum0
    rw [hFU, Finset.mem_image]
    exact ⟨a, haU, by funext i; rfl⟩
  -- Every pair in FI ×ˢ FJ either truncates (∃i, sum ≥ l) or lands in FU.
  -- Sum over pairs grouped by g := Φ p:
  --   ∑ p ∈ FI ×ˢ FJ, M(p) = ∑ g ∈ FU, (card {p : Φ p = g ∧ ¬trunc p}) • M_g
  -- where M_g := orderedMonomial (gradedX..) g, using hmono_zero for trunc pairs
  -- and orderedMonomial_mul85. Formal grouping: Finset.sum_fiberwise over univ (Fin d → ℕ)?? infinite.
  -- Instead: sum over p = sum over g ∈ FU of sum over fiber, via Finset.sum_fiberwise_of_maps_to.
  -- ===== final assembly =====
  -- Split pairs into truncated (contribute 0) and good (land in FU).
  -- Case split on c and on l=1.
  by_cases hl1 : l = 1
  · -- l = 1: every Fin 1 value is 0, and (l-1)=0, so sums are 0.
    subst hl1
    have hval0 : ∀ (e : Fin d → Fin 1) (i : Fin d), (e i).val = 0 := by
      intro e i; have := (e i).isLt; omega
    have hmono1 : ∀ e : Fin d → Fin 1,
        orderedMonomial (gradedX R 1 d) (fun i => (e i).val) = 1 := by
      intro e
      have hterm : ∀ i : Fin d, gradedX R 1 d i ^ (e i).val = 1 := by
        intro i; rw [hval0 e i, pow_zero]
      rw [orderedMonomial, List.ofFn_eq_map]
      have : (List.finRange d).map (fun i => gradedX R 1 d i ^ (e i).val) =
          (List.finRange d).map (fun _ => (1 : GradedAlgebra R 1 d)) := by
        apply List.map_congr_left
        intro i _
        exact hterm i
      rw [this]
      simp [List.map_const, List.prod_replicate]
    have hFI1 : FI = if r = 0 then Finset.univ else ∅ := by
      ext e
      rw [hFI, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      by_cases hr : r = 0
      · rw [if_pos hr]; simp only [Finset.mem_univ, true_iff]
        constructor
        · intro _; trivial
        · intro _
          refine ⟨fun i _ => hval0 e i, ?_⟩
          simp [hval0, hr]
      · rw [if_neg hr]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨_, hsum⟩
        -- hsum : ∑ i ∈ I, (e i).val = (I.card - 1) * (1 - 1) + r, LHS = 0, RHS = r
        have h0 : ∑ i ∈ I, (e i).val = 0 := Finset.sum_eq_zero (fun i _ => hval0 e i)
        rw [h0] at hsum
        simp at hsum
        exact hr hsum.symm
    have hFJ1 : FJ = if s = 0 then Finset.univ else ∅ := by
      ext f
      rw [hFJ, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      by_cases hs : s = 0
      · rw [if_pos hs]; simp only [Finset.mem_univ, true_iff]
        constructor
        · intro _; trivial
        · intro _
          refine ⟨fun i _ => hval0 f i, ?_⟩
          simp [hval0, hs]
      · rw [if_neg hs]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨_, hsum⟩
        have h0 : ∑ i ∈ J, (f i).val = 0 := Finset.sum_eq_zero (fun i _ => hval0 f i)
        rw [h0] at hsum
        simp at hsum
        exact hs hsum.symm
    -- FU for l=1: image is the singleton zero function iff r+s=0 (index (c-1)*(1-1)=0).
    have hFU1 : FU = if r + s = 0 then {(fun _ => (0 : ℕ))} else ∅ := by
      rw [hFU]
      by_cases hrs : r + s = 0
      · rw [if_pos hrs]
        have hFUall1 : FUall = Finset.univ := by
          ext a
          rw [hFUall, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          constructor
          · intro _; trivial
          · intro _
            refine ⟨fun i _ => hval0 a i, ?_⟩
            have h0 : ∑ i ∈ U, (a i).val = 0 := Finset.sum_eq_zero (fun i _ => hval0 a i)
            rw [h0]
            have : s + r = 0 := by omega
            simp [this]
        rw [hFUall1]
        -- image of univ under val-map: every a maps to fun _ => 0; image = singleton
        ext g
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          funext i
          exact hval0 a i
        · intro hg
          refine ⟨fun _ => (0 : Fin 1), ?_⟩
          · funext i
            rw [hg]
            rfl
      · rw [if_neg hrs]
        have hFUall1 : FUall = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rw [hFUall, Finset.mem_filter] at ha
          obtain ⟨_, _, hsum⟩ := ha
          have h0 : ∑ i ∈ U, (a i).val = 0 := Finset.sum_eq_zero (fun i _ => hval0 a i)
          rw [h0] at hsum
          simp at hsum
          exact hrs (by omega)
        rw [hFUall1, Finset.image_empty]
    -- evaluate both sides for l=1
    have hcard1 : (Finset.univ : Finset (Fin d → Fin 1)).card = 1 := by
      rw [Finset.card_univ]
      simp
    have hsum1 : ∀ (T : Finset (Fin d → Fin 1)), (∀ e ∈ T, orderedMonomial (gradedX R 1 d) (fun i => (e i).val) = 1) →
        ∑ e ∈ T, orderedMonomial (gradedX R 1 d) (fun i => (e i).val) = T.card := by
      intro T hT
      rw [Finset.sum_congr rfl hT, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hexp]
    by_cases hr : r = 0 <;> by_cases hs : s = 0
    · -- r = s = 0
      rw [hFI1, hFJ1, if_pos hr, if_pos hs] at *
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin d → Fin 1)) ×ˢ (Finset.univ : Finset (Fin d → Fin 1)),
          orderedMonomial (gradedX R 1 d) (fun i => (p.1 i).val + (p.2 i).val) = 1 := by
        intro p _
        have hz : ∀ i, (p.1 i).val + (p.2 i).val = 0 := fun i => by rw [hval0, hval0]
        have hterm2 : ∀ i : Fin d, gradedX R 1 d i ^ ((p.1 i).val + (p.2 i).val) = 1 := by
          intro i; rw [hz i, pow_zero]
        rw [orderedMonomial, List.ofFn_eq_map]
        simp only [hterm2]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_num [Finset.card_product, hcard1]
      -- RHS: scalar (1^..) • hElement U (0+0+..) ; hEU + hFU1
      have hEU' : hElement R 1 d U (r + s) = ∑ g ∈ FU, orderedMonomial (gradedX R 1 d) g := by
        have := hEU
        simpa using this
      rw [hEU', hFU1, if_pos (by omega : r + s = 0)]
      simp only [Finset.sum_singleton]
      -- orderedMonomial of zero function = 1; scalar = 1
      have hmono0 : orderedMonomial (gradedX R 1 d) (fun _ => (0 : ℕ)) = 1 := by
        rw [orderedMonomial, List.ofFn_eq_map]
        simp
      rw [hmono0]
    · -- r = 0, s ≠ 0: FJ empty ⇒ LHS 0; r+s ≠ 0 ⇒ FU empty ⇒ RHS 0
      have hrs : ¬ (r + s = 0) := by omega
      have hEU' : hElement R 1 d U (r + s) = ∑ g ∈ FU, orderedMonomial (gradedX R 1 d) g := by
        simpa using hEU
      simp only [Nat.sub_self, mul_zero, add_zero]
      rw [hFJ1, if_neg hs, hEU', hFU1, if_neg hrs]
      simp
    · -- r ≠ 0, s = 0: symmetric
      have hrs : ¬ (r + s = 0) := by omega
      have hEU' : hElement R 1 d U (r + s) = ∑ g ∈ FU, orderedMonomial (gradedX R 1 d) g := by
        simpa using hEU
      simp only [Nat.sub_self, mul_zero, add_zero]
      rw [hFI1, if_neg hr, hEU', hFU1, if_neg hrs]
      simp
    · -- both ≠ 0
      have hrs : ¬ (r + s = 0) := by omega
      have hEU' : hElement R 1 d U (r + s) = ∑ g ∈ FU, orderedMonomial (gradedX R 1 d) g := by
        simpa using hEU
      simp only [Nat.sub_self, mul_zero, add_zero]
      rw [hFI1, hFJ1, if_neg hr, if_neg hs, hEU', hFU1, if_neg hrs]
      simp
  -- ===== l ≥ 2 =====
  have hl2 : 2 ≤ l := by omega
  -- Key: for each g ∈ FU, the fiber {(e,f) ∈ FI×FJ : Φ(e,f)=g, ¬trunc} has card l^(c-1),
  -- except in vacuous cases where both sides are 0. We handle cases:
  -- (i) c ≥ 3 or (c = 2 ∧ ¬(r=0∧s=0)): both sides 0.
  -- (ii) c = 1: bijection.
  -- (iii) c = 2, r = s = 0: l-fold fiber.
  by_cases hvac : 3 ≤ c ∨ (c = 2 ∧ ¬ (r = 0 ∧ s = 0))
  · -- vacuous: RHS = 0 via FUall empty; LHS = 0 via every pair truncates.
    have hgt : (c - 2) * (l - 1) + r + s > 0 := by
      rcases hvac with h | ⟨hceq, hne⟩
      · have h1 : 1 ≤ (c - 2) * (l - 1) := by
          apply Nat.one_le_iff_ne_zero.mpr
          apply Nat.mul_ne_zero (by omega) (by omega)
        omega
      · rw [hceq]
        simp only [Nat.reduceSub]
        -- (2-2)*(l-1)=0, need r+s>0 from ¬(r=0∧s=0)
        have hrs : 0 < r + s := by
          by_contra hcon
          push Not at hcon
          exact hne ⟨by omega, by omega⟩
        omega
    have hc2 : 2 ≤ c := by rcases hvac with h | ⟨hceq, _⟩ <;> omega
    have hFUall_empty : FUall = ∅ := hFUempty_of_gt hc2 hgt
    have hFU_empty : FU = ∅ := by rw [hFU, hFUall_empty, Finset.image_empty]
    rw [hexp, hEU, hFU_empty]
    simp only [Finset.sum_empty, smul_zero]
    -- show every pair term is 0
    apply Finset.sum_eq_zero
    rintro ⟨e, f⟩ hp
    rw [Finset.mem_product] at hp
    by_cases htr : ∃ i, (e i).val + (f i).val ≥ l
    · exact hmono_zero e f htr
    · push Not at htr
      have hlt : ∀ i, (e i).val + (f i).val < l := fun i => by
        have := htr i; omega
      have hg := hmemFU e f hp.1 hp.2 hlt
      rw [hFU_empty] at hg
      exact absurd hg (Finset.notMem_empty _)
  -- ===== remaining: c = 1, or (c = 2 ∧ r = 0 ∧ s = 0) =====
  have hvac' : (c < 3) ∧ (c = 2 → r = 0 ∧ s = 0) := by
    constructor
    · by_contra hcon
      exact hvac (Or.inl (by omega))
    · intro hceq
      by_contra hcon
      exact hvac (Or.inr ⟨hceq, hcon⟩)
  have hc_le : c ≤ 2 := by omega
  -- fibre-card fact (proved by cases below)
  have hmain : ∀ g ∈ FU,
      ((FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
        (fun i => (p.1 i).val + (p.2 i).val) = g)).card = l ^ (c - 1) := by
    by_cases hc1 : c = 1
    · -- c = 1: fibre is a singleton. l^(c-1) = l^0 = 1.
      rw [hc1]
      simp only [Nat.sub_self, pow_zero]
      intro g hg
      rw [hFU, Finset.mem_image] at hg
      obtain ⟨a, ha, hag⟩ := hg
      rw [hFUall, Finset.mem_filter] at ha
      obtain ⟨_, ha0, ha1⟩ := ha
      obtain ⟨b, hbB⟩ : ∃ b, B = {b} := Finset.card_eq_one.mp (by rw [← hc, hc1])
      have hbmem : b ∈ B := by rw [hbB]; exact Finset.mem_singleton_self b
      have hbI : b ∈ I := ((memB b).mp hbmem).1
      have hbJ : b ∈ J := ((memB b).mp hbmem).2
      have hBsum : ∀ h : Fin d → ℕ, ∑ i ∈ B, h i = h b := by
        intro h; rw [hbB, Finset.sum_singleton]
      -- a_i ≤ l-1 on U
      have ha_le : ∀ i ∈ U, (a i).val ≤ l - 1 := by
        intro i _
        have := (a i).isLt
        omega
      -- eb, fb forced values and bounds
      set eb : ℕ := ((I.card - 1) * (l - 1) + r) - ∑ i ∈ A, (a i).val with heb
      set fb : ℕ := ((J.card - 1) * (l - 1) + s) - ∑ i ∈ Cc, (a i).val with hfb
      have hcardA : (I.card - 1) = A.card := by
        have h1 : I.card = A.card + 1 := by
          have := hcardI
          rw [hbB, Finset.card_singleton] at this
          omega
        omega
      have hcardC : (J.card - 1) = Cc.card := by
        have h1 : J.card = Cc.card + 1 := by
          have := hcardJ
          rw [hbB, Finset.card_singleton] at this
          omega
        omega
      have hUcard1 : (U.card - 1) = A.card + Cc.card := by
        have h1 := hcardU
        rw [hbB, Finset.card_singleton] at h1
        omega
      have hsumA_le : ∑ i ∈ A, (a i).val ≤ A.card * (l - 1) := by
        calc ∑ i ∈ A, (a i).val ≤ ∑ i ∈ A, (l - 1) := by
              apply Finset.sum_le_sum
              intro i hi
              exact ha_le i (by
                have hiI := ((memA i).mp hi).1
                rw [hU]; exact Finset.mem_union_left J hiI)
        _ = A.card * (l - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsumC_le : ∑ i ∈ Cc, (a i).val ≤ Cc.card * (l - 1) := by
        calc ∑ i ∈ Cc, (a i).val ≤ ∑ i ∈ Cc, (l - 1) := by
              apply Finset.sum_le_sum
              intro i hi
              exact ha_le i (by
                have hiJ := ((memC i).mp hi).1
                rw [hU]; exact Finset.mem_union_right I hiJ)
        _ = Cc.card * (l - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have heb_nonneg : ∑ i ∈ A, (a i).val ≤ (I.card - 1) * (l - 1) + r := by
        rw [hcardA]; have := hsumA_le; omega
      have hfb_nonneg : ∑ i ∈ Cc, (a i).val ≤ (J.card - 1) * (l - 1) + s := by
        rw [hcardC]; have := hsumC_le; omega
      have hsumU : ∑ i ∈ U, (a i).val = ∑ i ∈ A, (a i).val + (a b).val + ∑ i ∈ Cc, (a i).val := by
        rw [sumU_split, hBsum]
      have hebfb : eb + fb = (a b).val := by
        rw [heb, hfb]
        have h1 : ((I.card - 1) * (l - 1) + r) - ∑ i ∈ A, (a i).val +
            (((J.card - 1) * (l - 1) + s) - ∑ i ∈ Cc, (a i).val) =
            ((A.card + Cc.card) * (l - 1) + (r + s)) - (∑ i ∈ A, (a i).val + ∑ i ∈ Cc, (a i).val) := by
          rw [hcardA, hcardC]
          rw [add_mul]
          omega
        rw [h1]
        -- ha1 with hc1: sum_U = (U.card-1)*(l-1) + (s+r+(1-1)*(l-1))
        rw [hc1] at ha1
        simp only [Nat.reduceSub, zero_mul, add_zero] at ha1
        rw [hsumU, hUcard1] at ha1
        omega
      have heb_lt : eb < l := by
        have h1 : eb ≤ (a b).val := by omega
        have h2 := (a b).isLt
        omega
      have hfb_lt : fb < l := by
        have h1 : fb ≤ (a b).val := by omega
        have h2 := (a b).isLt
        omega
      -- candidate pair
      set e0 : Fin d → Fin l := fun i =>
        if i = b then ⟨eb, heb_lt⟩
        else if i ∈ A then a i
        else ⟨0, hl⟩ with he0def
      set f0 : Fin d → Fin l := fun i =>
        if i = b then ⟨fb, hfb_lt⟩
        else if i ∈ Cc then a i
        else ⟨0, hl⟩ with hf0def
      have he0b : (e0 b).val = eb := by simp [he0def]
      have hf0b : (f0 b).val = fb := by simp [hf0def]
      have he0A : ∀ i ∈ A, (e0 i).val = (a i).val := by
        intro i hi
        have hne : i ≠ b := by
          intro hcon; subst hcon
          exact absurd hbmem (by
            have := (memA i).mp hi
            exact fun hbB' => this.2 ((memB i).mp hbB').2)
        simp [he0def, hne, hi]
      have hf0C : ∀ i ∈ Cc, (f0 i).val = (a i).val := by
        intro i hi
        have hne : i ≠ b := by
          intro hcon; subst hcon
          exact absurd hbmem (by
            have := (memC i).mp hi
            exact fun hbB' => this.2 ((memB i).mp hbB').1)
        simp [hf0def, hne, hi]
      have hf0A : ∀ i ∈ A, (f0 i).val = 0 := by
        intro i hi
        have hne : i ≠ b := by
          intro hcon; subst hcon
          exact absurd hbmem (by
            have := (memA i).mp hi
            exact fun hbB' => this.2 ((memB i).mp hbB').2)
        have hnotC : i ∉ Cc := by
          intro hC
          exact ((memC i).mp hC).2 ((memA i).mp hi).1
        simp [hf0def, hne, hnotC]
      have he0C : ∀ i ∈ Cc, (e0 i).val = 0 := by
        intro i hi
        have hne : i ≠ b := by
          intro hcon; subst hcon
          exact absurd hbmem (by
            have := (memC i).mp hi
            exact fun hbB' => this.2 ((memB i).mp hbB').1)
        have hnotA : i ∉ A := by
          intro hA'
          exact ((memA i).mp hA').2 ((memC i).mp hi).1
        simp [he0def, hne, hnotA]
      have he0out : ∀ i ∉ U, (e0 i).val = 0 ∧ (f0 i).val = 0 := by
        intro i hi
        have hne : i ≠ b := by
          intro hcon; subst hcon
          apply hi
          rw [hU]; exact Finset.mem_union_left J hbI
        have hnotA : i ∉ A := by
          intro hA'
          apply hi
          rw [hU]; exact Finset.mem_union_left J ((memA i).mp hA').1
        have hnotC : i ∉ Cc := by
          intro hC'
          apply hi
          rw [hU]; exact Finset.mem_union_right I ((memC i).mp hC').1
        exact ⟨by simp [he0def, hne, hnotA], by simp [hf0def, hne, hnotC]⟩
      have he0FI : e0 ∈ FI := by
        rw [hFI, Finset.mem_filter]
        refine ⟨Finset.mem_univ e0, ?_, ?_⟩
        · intro i hiI
          by_cases hiU : i ∈ U
          · rcases (memU i).mp hiU with h | h | h
            · exact absurd ((memA i).mp h).1 hiI
            · -- i ∈ B so i = b
              have hib : i = b := by
                rw [hbB] at h; exact Finset.mem_singleton.mp h
              subst hib; exact absurd hbI hiI
            · rw [he0C i h]
          · exact (he0out i hiU).1
        · rw [sumI_split, hBsum]
          rw [Finset.sum_congr rfl he0A, he0b, heb]
          omega
      have hf0FJ : f0 ∈ FJ := by
        rw [hFJ, Finset.mem_filter]
        refine ⟨Finset.mem_univ f0, ?_, ?_⟩
        · intro i hiJ
          by_cases hiU : i ∈ U
          · rcases (memU i).mp hiU with h | h | h
            · rw [hf0A i h]
            · have hib : i = b := by
                rw [hbB] at h; exact Finset.mem_singleton.mp h
              subst hib; exact absurd hbJ hiJ
            · exact absurd ((memC i).mp h).1 hiJ
          · exact (he0out i hiU).2
        · rw [sumJ_split, hBsum]
          rw [Finset.sum_congr rfl hf0C, hf0b, hfb]
          omega
      have hpair : (∀ i, (e0 i).val + (f0 i).val < l) ∧ (fun i => (e0 i).val + (f0 i).val) = g := by
        constructor
        · intro i
          by_cases hiU : i ∈ U
          · rcases (memU i).mp hiU with h | h | h
            · rw [he0A i h, hf0A i h]
              have := (a i).isLt
              omega
            · have hib : i = b := by
                rw [hbB] at h; exact Finset.mem_singleton.mp h
              subst hib
              rw [he0b, hf0b, hebfb]
              exact (a i).isLt
            · rw [he0C i h, hf0C i h]
              have := (a i).isLt
              omega
          · obtain ⟨h1, h2⟩ := he0out i hiU
            rw [h1, h2]
            exact hl
        · funext i
          have hval : (e0 i).val + (f0 i).val = (a i).val := by
            by_cases hiU : i ∈ U
            · rcases (memU i).mp hiU with h | h | h
              · rw [he0A i h, hf0A i h, add_zero]
              · have hib : i = b := by
                  rw [hbB] at h; exact Finset.mem_singleton.mp h
                subst hib
                rw [he0b, hf0b, hebfb]
              · rw [he0C i h, hf0C i h, zero_add]
            · obtain ⟨h1, h2⟩ := he0out i hiU
              rw [h1, h2, add_zero]
              exact (ha0 i hiU).symm
          rw [hval, ← hag]
      -- uniqueness: any fiber element equals (e0, f0)
      have huniq : ∀ p ∈ (FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
            (fun i => (p.1 i).val + (p.2 i).val) = g), p = (e0, f0) := by
        rintro ⟨e, f⟩ hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨heI, hfJ⟩, -, hpeq⟩ := hp
        rw [hFI, Finset.mem_filter] at heI
        rw [hFJ, Finset.mem_filter] at hfJ
        obtain ⟨_, he0', he1'⟩ := heI
        obtain ⟨_, hf0', hf1'⟩ := hfJ
        have hsum_eq : ∀ i, (e i).val + (f i).val = (a i).val := by
          intro i
          have h1 := congrFun hpeq i
          have h2 := congrFun hag i
          simp only at h1 h2
          rw [h1, h2]
        have heq : ∀ i, e i = e0 i ∧ f i = f0 i := by
          intro i
          have hAi : i ∈ A ∨ i ∈ Cc ∨ i = b ∨ i ∉ U := by
            by_cases hiU : i ∈ U
            · rcases (memU i).mp hiU with h | h | h
              · exact Or.inl h
              · have hib : i = b := by
                  rw [hbB] at h; exact Finset.mem_singleton.mp h
                exact Or.inr (Or.inr (Or.inl hib))
              · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr hiU))
          rcases hAi with h | h | h | h
          · have hfAz : (f i).val = 0 := hf0' i (fun hiJ => ((memA i).mp h).2 hiJ)
            have h1 : (e i).val = (a i).val := by
              have := hsum_eq i; rw [hfAz, add_zero] at this; exact this
            constructor
            · apply Fin.val_injective
              rw [h1, he0A i h]
            · apply Fin.val_injective
              rw [hfAz, hf0A i h]
          · have heCz : (e i).val = 0 := he0' i (fun hiI => ((memC i).mp h).2 hiI)
            have h1 : (f i).val = (a i).val := by
              have := hsum_eq i; rw [heCz, zero_add] at this; exact this
            constructor
            · apply Fin.val_injective
              rw [heCz, he0C i h]
            · apply Fin.val_injective
              rw [h1, hf0C i h]
          · subst h
            -- e_b forced by sum_I
            have hsumIe : ∑ i ∈ I, (e i).val = ∑ i ∈ A, (e i).val + (e i).val := by
              rw [sumI_split, hBsum]
            have hsum_f : ∀ i ∈ A, (e i).val = (a i).val := by
              intro i hi
              have hfAz : (f i).val = 0 := hf0' i (fun hiJ => ((memA i).mp hi).2 hiJ)
              have := hsum_eq i; rw [hfAz, add_zero] at this; exact this
            rw [Finset.sum_congr rfl hsum_f] at hsumIe
            rw [he1'] at hsumIe
            -- heb : eb = ((I.card-1)*(l-1)+r) - ∑_A a (set definition, reversed)
            have heb_eq : (e i).val = eb := by
              rw [heb]; omega
            have hfb_eq : (f i).val = fb := by
              have h1 := hsum_eq i
              rw [heb_eq] at h1
              omega
            exact ⟨Fin.val_injective (by rw [heb_eq, he0b]), Fin.val_injective (by rw [hfb_eq, hf0b])⟩
          · obtain ⟨h1, h2⟩ := he0out i h
            have hez : (e i).val = 0 := he0' i (fun hiI => h (by rw [hU]; exact Finset.mem_union_left J hiI))
            have hfz : (f i).val = 0 := hf0' i (fun hiJ => h (by rw [hU]; exact Finset.mem_union_right I hiJ))
            exact ⟨Fin.val_injective (by rw [hez, h1]), Fin.val_injective (by rw [hfz, h2])⟩
        apply Prod.ext
        · funext i; exact (heq i).1
        · funext i; exact (heq i).2
      -- conclude card = 1
      have hsub : (FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
            (fun i => (p.1 i).val + (p.2 i).val) = g) = {(e0, f0)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hp
          have hp2 : p ∈ (FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
            (fun i => (p.1 i).val + (p.2 i).val) = g) := by
            rw [Finset.mem_filter]
            exact hp
          exact huniq p hp2
        · intro hp
          subst hp
          rw [Finset.mem_product]
          refine ⟨⟨?_, ?_⟩, hpair.1, hpair.2⟩
          · exact he0FI
          · exact hf0FJ
      rw [hsub, Finset.card_singleton]
    · -- c = 2, r = s = 0: fibre card = l.
      have hc2eq : c = 2 := by omega
      have hrs0 : r = 0 ∧ s = 0 := hvac'.2 hc2eq
      obtain ⟨rfl, rfl⟩ := hrs0
      rw [hc2eq]
      simp only [Nat.reduceSub, pow_one]
      intro g hg
      rw [hFU, Finset.mem_image] at hg
      obtain ⟨a, ha, hag⟩ := hg
      rw [hFUall, Finset.mem_filter] at ha
      obtain ⟨_, ha0, ha1⟩ := ha
      -- B = {b1, b2}
      obtain ⟨b1, b2, hb12, hbB⟩ : ∃ x y, x ≠ y ∧ B = {x, y} :=
        Finset.card_eq_two.mp (by rw [← hc, hc2eq])
      have hb1B : b1 ∈ B := by rw [hbB]; exact Finset.mem_insert_self b1 {b2}
      have hb2B : b2 ∈ B := by rw [hbB]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)
      have hb1I : b1 ∈ I := ((memB b1).mp hb1B).1
      have hb1J : b1 ∈ J := ((memB b1).mp hb1B).2
      have hb2I : b2 ∈ I := ((memB b2).mp hb2B).1
      have hb2J : b2 ∈ J := ((memB b2).mp hb2B).2
      have hBsum : ∀ h : Fin d → ℕ, ∑ i ∈ B, h i = h b1 + h b2 := by
        intro h
        rw [hbB, Finset.sum_pair hb12]
      have hcardA : (I.card - 1) = A.card + 1 := by
        have h1 := hcardI
        rw [hbB, Finset.card_pair hb12] at h1
        omega
      have hcardC : (J.card - 1) = Cc.card + 1 := by
        have h1 := hcardJ
        rw [hbB, Finset.card_pair hb12] at h1
        omega
      -- a_i = l-1 on U
      have ha_top : ∀ i ∈ U, (a i).val = l - 1 := by
        intro i hiU
        by_contra hne
        have hlt : (a i).val < l - 1 := by
          have := (a i).isLt
          omega
        have hsum_top : ∑ j ∈ U, (a j).val = U.card * (l - 1) := by
          rw [ha1, hc2eq]
          -- (U.card-1)*(l-1) + (0+0+(2-1)*(l-1)) = U.card*(l-1)
          obtain ⟨u, hu⟩ : ∃ u, U.card = u + 1 := ⟨U.card - 1, by omega⟩
          rw [hu]
          simp only [Nat.add_sub_cancel]
          ring
        have hlt_sum : ∑ j ∈ U, (a j).val < ∑ j ∈ U, (l - 1) := by
          apply Finset.sum_lt_sum
          · intro j _
            have := (a j).isLt
            omega
          · exact ⟨i, hiU, hlt⟩
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt_sum
        rw [hsum_top] at hlt_sum
        rw [mul_comm] at hlt_sum
        exact (lt_irrefl _) hlt_sum
      -- the parametrized pair for t : Fin l
      set mkE : Fin l → (Fin d → Fin l) := fun t i =>
        if i = b1 then t
        else if i = b2 then ⟨(l - 1) - (t : ℕ), by have := t.isLt; omega⟩
        else if i ∈ A then a i
        else ⟨0, hl⟩ with hmkE
      set mkF : Fin l → (Fin d → Fin l) := fun t i =>
        if i = b1 then ⟨(l - 1) - (t : ℕ), by have := t.isLt; omega⟩
        else if i = b2 then t
        else if i ∈ Cc then a i
        else ⟨0, hl⟩ with hmkF
      have hmkE_b1 : ∀ t : Fin l, (mkE t b1).val = (t : ℕ) := by
        intro t; simp [hmkE]
      have hmkE_b2 : ∀ t : Fin l, (mkE t b2).val = (l - 1) - (t : ℕ) := by
        intro t
        have hne : b2 ≠ b1 := Ne.symm hb12
        simp [hmkE, hne]
      have hmkF_b1 : ∀ t : Fin l, (mkF t b1).val = (l - 1) - (t : ℕ) := by
        intro t; simp [hmkF]
      have hmkF_b2 : ∀ t : Fin l, (mkF t b2).val = (t : ℕ) := by
        intro t
        have hne : b2 ≠ b1 := Ne.symm hb12
        simp [hmkF, hne]
      have hmkE_A : ∀ (t : Fin l) (i : Fin d), i ∈ A → (mkE t i).val = (a i).val := by
        intro t i hi
        have hne1 : i ≠ b1 := by
          intro hcon; subst hcon
          exact ((memA i).mp hi).2 ((memB i).mp hb1B).2
        have hne2 : i ≠ b2 := by
          intro hcon; subst hcon
          exact ((memA i).mp hi).2 ((memB i).mp hb2B).2
        simp [hmkE, hne1, hne2, hi]
      have hmkF_C : ∀ (t : Fin l) (i : Fin d), i ∈ Cc → (mkF t i).val = (a i).val := by
        intro t i hi
        have hne1 : i ≠ b1 := by
          intro hcon; subst hcon
          exact ((memC i).mp hi).2 ((memB i).mp hb1B).1
        have hne2 : i ≠ b2 := by
          intro hcon; subst hcon
          exact ((memC i).mp hi).2 ((memB i).mp hb2B).1
        simp [hmkF, hne1, hne2, hi]
      have hmkF_A : ∀ (t : Fin l) (i : Fin d), i ∈ A → (mkF t i).val = 0 := by
        intro t i hi
        have hne1 : i ≠ b1 := by
          intro hcon; subst hcon
          exact ((memA i).mp hi).2 ((memB i).mp hb1B).2
        have hne2 : i ≠ b2 := by
          intro hcon; subst hcon
          exact ((memA i).mp hi).2 ((memB i).mp hb2B).2
        have hnotC : i ∉ Cc := fun hC => ((memC i).mp hC).2 ((memA i).mp hi).1
        simp [hmkF, hne1, hne2, hnotC]
      have hmkE_C : ∀ (t : Fin l) (i : Fin d), i ∈ Cc → (mkE t i).val = 0 := by
        intro t i hi
        have hne1 : i ≠ b1 := by
          intro hcon; subst hcon
          exact ((memC i).mp hi).2 ((memB i).mp hb1B).1
        have hne2 : i ≠ b2 := by
          intro hcon; subst hcon
          exact ((memC i).mp hi).2 ((memB i).mp hb2B).1
        have hnotA : i ∉ A := fun hA' => ((memA i).mp hA').2 ((memC i).mp hi).1
        simp [hmkE, hne1, hne2, hnotA]
      have hmk_out : ∀ (t : Fin l) (i : Fin d), i ∉ U → (mkE t i).val = 0 ∧ (mkF t i).val = 0 := by
        intro t i hi
        have hne1 : i ≠ b1 := fun hcon => hi (by rw [hcon, hU]; exact Finset.mem_union_left J hb1I)
        have hne2 : i ≠ b2 := fun hcon => hi (by rw [hcon, hU]; exact Finset.mem_union_left J hb2I)
        have hnotA : i ∉ A := fun hA' => hi (by rw [hU]; exact Finset.mem_union_left J ((memA i).mp hA').1)
        have hnotC : i ∉ Cc := fun hC' => hi (by rw [hU]; exact Finset.mem_union_right I ((memC i).mp hC').1)
        exact ⟨by simp [hmkE, hne1, hne2, hnotA], by simp [hmkF, hne1, hne2, hnotC]⟩
      have hsumA_top : ∑ i ∈ A, (a i).val = A.card * (l - 1) := by
        rw [Finset.sum_eq_card_nsmul (fun i hi => ha_top i (by
          rw [hU]; exact Finset.mem_union_left J ((memA i).mp hi).1)), smul_eq_mul]
      have hsumC_top : ∑ i ∈ Cc, (a i).val = Cc.card * (l - 1) := by
        rw [Finset.sum_eq_card_nsmul (fun i hi => ha_top i (by
          rw [hU]; exact Finset.mem_union_right I ((memC i).mp hi).1)), smul_eq_mul]
      -- membership of parametrized pair in the fibre
      have hpair_mem : ∀ t : Fin l, (mkE t, mkF t) ∈ (FI ×ˢ FJ).filter
          (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
            (fun i => (p.1 i).val + (p.2 i).val) = g) := by
        intro t
        rw [Finset.mem_filter, Finset.mem_product]
        have hval : ∀ i, (mkE t i).val + (mkF t i).val = (a i).val := by
          intro i
          have ht : (t : ℕ) < l := t.isLt
          by_cases hiU : i ∈ U
          · rcases (memU i).mp hiU with h | h | h
            · rw [hmkE_A t i h, hmkF_A t i h, add_zero]
            · -- i ∈ B: i = b1 or b2
              rw [hbB] at h
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h1 | h2
              · subst h1
                rw [hmkE_b1, hmkF_b1, ha_top _ hiU]
                have ht' : (t : ℕ) < l := t.isLt
                omega
              · subst h2
                rw [hmkE_b2, hmkF_b2, ha_top _ hiU]
                have ht' : (t : ℕ) < l := t.isLt
                omega
            · rw [hmkE_C t i h, hmkF_C t i h, zero_add]
          · obtain ⟨h1, h2⟩ := hmk_out t i hiU
            rw [h1, h2, add_zero]
            exact (ha0 i hiU).symm
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · -- mkE ∈ FI
          rw [hFI, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro i hiI
            by_cases hiU : i ∈ U
            · rcases (memU i).mp hiU with h | h | h
              · exact absurd ((memA i).mp h).1 hiI
              · rw [hbB] at h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h1 | h2
                · subst h1; exact absurd hb1I hiI
                · subst h2; exact absurd hb2I hiI
              · exact hmkE_C t i h
            · exact (hmk_out t i hiU).1
          · rw [sumI_split, hBsum, Finset.sum_congr rfl (hmkE_A t), hmkE_b1, hmkE_b2, hsumA_top, hcardA]
            have ht : (t : ℕ) < l := t.isLt
            -- goal: A.card*(l-1) + (t + ((l-1)-t)) = (A.card+1)*(l-1) + 0
            rw [add_mul, one_mul]
            omega
        · rw [hFJ, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro i hiJ
            by_cases hiU : i ∈ U
            · rcases (memU i).mp hiU with h | h | h
              · exact hmkF_A t i h
              · rw [hbB] at h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h1 | h2
                · subst h1; exact absurd hb1J hiJ
                · subst h2; exact absurd hb2J hiJ
              · exact absurd ((memC i).mp h).1 hiJ
            · exact (hmk_out t i hiU).2
          · rw [sumJ_split, hBsum, Finset.sum_congr rfl (hmkF_C t), hmkF_b1, hmkF_b2, hsumC_top, hcardC]
            have ht : (t : ℕ) < l := t.isLt
            rw [add_mul, one_mul]
            omega
        · intro i
          rw [hval i]
          have := (a i).isLt
          omega
        · funext i
          rw [hval i]; exact congrFun hag i
      -- bijection: fibre → Fin l via e_{b1} value; inverse t ↦ pair
      have hcardbij : ((FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
            (fun i => (p.1 i).val + (p.2 i).val) = g)).card = (Finset.univ : Finset (Fin l)).card := by
        apply Finset.card_bij (fun p hp => (⟨(p.1 b1).val, by
          rw [Finset.mem_filter] at hp
          exact (p.1 b1).isLt⟩ : Fin l))
        · intro p _
          exact Finset.mem_univ _
        · -- injective: e_{b1} determines pair
          rintro ⟨e, f⟩ hp ⟨e', f'⟩ hp' hval
          have ht : (⟨(e b1).val, (e b1).isLt⟩ : Fin l) = ⟨(e' b1).val, (e' b1).isLt⟩ := hval
          have heb : (e b1).val = (e' b1).val := congrArg Fin.val ht
          -- helper: any fibre element is determined by t=(e b1).val
          have hdet : ∀ (E F : Fin d → Fin l),
              (E ∈ FI ∧ F ∈ FJ ∧ (∀ i, (E i).val + (F i).val < l) ∧
                (fun i => (E i).val + (F i).val) = g) →
              E = mkE ⟨(E b1).val, (E b1).isLt⟩ ∧ F = mkF ⟨(E b1).val, (E b1).isLt⟩ := by
            intro E F hEF
            obtain ⟨hEI, hFJ', -, hpeq⟩ := hEF
            rw [hFI, Finset.mem_filter] at hEI
            rw [hFJ, Finset.mem_filter] at hFJ'
            obtain ⟨_, hE0, hE1⟩ := hEI
            obtain ⟨_, hF0, hF1⟩ := hFJ'
            set t : Fin l := ⟨(E b1).val, (E b1).isLt⟩ with htdef
            have hsum_eq : ∀ i, (E i).val + (F i).val = (a i).val := by
              intro i
              exact (congrFun hpeq i).trans (congrFun hag i).symm
            have hE_b2 : (E b2).val = (l - 1) - (E b1).val := by
              have hsumIe : ∑ i ∈ I, (E i).val = ∑ i ∈ A, (E i).val + ∑ i ∈ B, (E i).val := sumI_split _
              have hsumA_E : ∀ i ∈ A, (E i).val = (a i).val := by
                intro i hi
                have hfz : (F i).val = 0 := hF0 i (fun hiJ => ((memA i).mp hi).2 hiJ)
                have h1 := hsum_eq i; rw [hfz, add_zero] at h1; exact h1
              rw [Finset.sum_congr rfl hsumA_E, hsumA_top, hBsum] at hsumIe
              rw [hE1, hcardA] at hsumIe
              have htlt := (E b1).isLt
              have hb2lt := (E b2).isLt
              -- hsumIe : (A.card+1)*(l-1)+0 = A.card*(l-1) + ((E b1).val+(E b2).val) after rewrites? check orientation
              rw [add_mul, one_mul] at hsumIe
              omega
            have hF_b1 : (F b1).val = (l - 1) - (E b1).val := by
              have h1 := hsum_eq b1
              rw [ha_top b1 (by rw [hU]; exact Finset.mem_union_left J hb1I)] at h1
              have htlt := (E b1).isLt
              omega
            have hF_b2 : (F b2).val = (E b1).val := by
              have h1 := hsum_eq b2
              rw [ha_top b2 (by rw [hU]; exact Finset.mem_union_left J hb2I)] at h1
              rw [hE_b2] at h1
              have htlt := (E b1).isLt
              have hb2lt := (E b2).isLt
              have hFlt := (F b2).isLt
              omega
            constructor
            · funext i
              apply Fin.val_injective
              by_cases hiU : i ∈ U
              · rcases (memU i).mp hiU with h | h | h
                · have hfz : (F i).val = 0 := hF0 i (fun hiJ => ((memA i).mp h).2 hiJ)
                  have h1 := hsum_eq i; rw [hfz, add_zero] at h1
                  rw [h1, hmkE_A t i h]
                · rw [hbB] at h
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h
                  rcases h with h1 | h2
                  · subst h1; rw [hmkE_b1]
                  · subst h2; rw [hmkE_b2]; exact hE_b2
                · have hez : (E i).val = 0 := hE0 i (fun hiI => ((memC i).mp h).2 hiI)
                  rw [hez, hmkE_C t i h]
              · have hex : (E i).val = 0 := hE0 i (fun hiI => hiU (by rw [hU]; exact Finset.mem_union_left J hiI))
                rw [hex, (hmk_out t i hiU).1]
            · funext i
              apply Fin.val_injective
              by_cases hiU : i ∈ U
              · rcases (memU i).mp hiU with h | h | h
                · have hfz : (F i).val = 0 := hF0 i (fun hiJ => ((memA i).mp h).2 hiJ)
                  rw [hfz, hmkF_A t i h]
                · rw [hbB] at h
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h
                  rcases h with h1 | h2
                  · subst h1; rw [hmkF_b1]; exact hF_b1
                  · subst h2; rw [hmkF_b2]; exact hF_b2
                · have h1 := hsum_eq i
                  have hez : (E i).val = 0 := hE0 i (fun hiI => ((memC i).mp h).2 hiI)
                  rw [hez, zero_add] at h1
                  rw [h1, hmkF_C t i h]
              · have hfx : (F i).val = 0 := hF0 i (fun hiJ => hiU (by rw [hU]; exact Finset.mem_union_right I hiJ))
                rw [hfx, (hmk_out t i hiU).2]
          have hpe1 : ∀ {e f : Fin d → Fin l} (hp : (e, f) ∈ (FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧ (fun i => (p.1 i).val + (p.2 i).val) = g)),
              e = mkE ⟨(e b1).val, (e b1).isLt⟩ ∧ f = mkF ⟨(e b1).val, (e b1).isLt⟩ := by
            intro e f hp
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact hdet e f ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
          obtain ⟨h1, h2⟩ := hpe1 hp
          obtain ⟨h3, h4⟩ := hpe1 hp'
          have hfin : (⟨(e b1).val, (e b1).isLt⟩ : Fin l) = ⟨(e' b1).val, (e' b1).isLt⟩ := ht
          apply Prod.ext
          · rw [h1, h3, hfin]
          · rw [h2, h4, hfin]
        · -- surjective: inverse is t ↦ (mkE t, mkF t)
          intro t _
          exact ⟨(mkE t, mkF t), hpair_mem t, Fin.ext (hmkE_b1 t)⟩
      rw [hcardbij, Finset.card_univ, Fintype.card_fin]

  -- ===== assembly from hmain =====
  have hsmul : ∀ (n : ℕ) (x : GradedAlgebra R l d), ((n : R) • x) = n • x := by
    intro n x
    rw [Algebra.smul_def, map_natCast, nsmul_eq_mul]
  have hscalar : ((l : R) ^ (c - 1)) • (∑ g ∈ FU, orderedMonomial (gradedX R l d) g) =
      ∑ g ∈ FU, (l ^ (c - 1)) • orderedMonomial (gradedX R l d) g := by
    have hcast : ((l : R) ^ (c - 1)) = ((l ^ (c - 1) : ℕ) : R) := by push_cast; ring
    rw [hcast, hsmul, Finset.smul_sum]
  rw [hexp, hEU, hscalar]
  -- LHS = sum over good pairs = sum over FU of fibre sums
  set Sgood := (FI ×ˢ FJ).filter (fun p => ∀ i, (p.1 i).val + (p.2 i).val < l) with hSgood
  have hLHS : ∑ p ∈ FI ×ˢ FJ, orderedMonomial (gradedX R l d) (fun i => (p.1 i).val + (p.2 i).val) =
      ∑ p ∈ Sgood, orderedMonomial (gradedX R l d) (fun i => (p.1 i).val + (p.2 i).val) := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro p hp hpnot
    rw [Finset.mem_filter] at hpnot
    push Not at hpnot
    have hp' := hpnot hp
    obtain ⟨i, hi⟩ := hp'
    exact hmono_zero p.1 p.2 ⟨i, by omega⟩
  rw [hLHS]
  have hgroup := Finset.sum_fiberwise_of_maps_to (s := Sgood) (t := FU)
    (g := fun p => (fun i => (p.1 i).val + (p.2 i).val)) ?_ 
    (f := fun p => orderedMonomial (gradedX R l d) (fun i => (p.1 i).val + (p.2 i).val))
  · rw [← hgroup]
    apply Finset.sum_congr rfl
    intro g hg
    -- fibre inside Sgood equals filter in hmain
    have hfib : Sgood.filter (fun p => (fun i => (p.1 i).val + (p.2 i).val) = g) =
        (FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
          (fun i => (p.1 i).val + (p.2 i).val) = g) := by
      rw [hSgood, Finset.filter_filter]
    rw [hfib]
    have hterm : ∀ p ∈ (FI ×ˢ FJ).filter (fun p => (∀ i, (p.1 i).val + (p.2 i).val < l) ∧
          (fun i => (p.1 i).val + (p.2 i).val) = g),
        orderedMonomial (gradedX R l d) (fun i => (p.1 i).val + (p.2 i).val) =
          orderedMonomial (gradedX R l d) g := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [hp.2.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hmain g hg]
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hmemFU p.1 p.2 hp.1.1 hp.1.2 hp.2
end QAlgorithms.Papers.Independent.Intake100.P40

end

theorem solution (R : Type*) [CommRing R] (l d : ℕ) (hl : 0 < l)
    (I J : Finset (Fin d)) (hIJ : 0 < (I ∩ J).card) (r s : ℕ) :
    QAlgorithms.Papers.Independent.Intake100.P40.hElement R l d I r *
      QAlgorithms.Papers.Independent.Intake100.P40.hElement R l d J s =
      ((l : R) ^ ((I ∩ J).card - 1)) •
        QAlgorithms.Papers.Independent.Intake100.P40.hElement R l d (I ∪ J) (r + s + ((I ∩ J).card - 1) * (l - 1)) :=
  QAlgorithms.Papers.Independent.Intake100.P40.hElement_product R l d hl I J hIJ r s

