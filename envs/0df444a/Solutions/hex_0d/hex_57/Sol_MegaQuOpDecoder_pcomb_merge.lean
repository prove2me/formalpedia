-- Prove2me | solution 1 for MegaQuOpDecoder.pcomb_merge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T07:21:51.842891+00:00
-- url     : https://prove2.me/submissions/5459b29f-a6d4-4a70-a171-5f5ce0d0e50c

import Mathlib
import Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset MegaQuOpDecoder

private lemma configProb_split_two {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (x : E → ZMod 2) {j k : E} (hjk : j ≠ k) :
    configProb p x =
      (if x j = 1 then p j else 1 - p j) *
      (if x k = 1 then p k else 1 - p k) *
      ∏ e ∈ (univ.erase k).erase j, (if x e = 1 then p e else 1 - p e) := by
  unfold configProb
  rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
  have hj_mem : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ j⟩
  rw [← Finset.mul_prod_erase (univ.erase k) _ hj_mem]
  ring

private lemma configProb_subtype_split {E : Type*} [Fintype E] [DecidableEq E] {j k : E}
    (p' : {e : E // e ≠ k} → ℝ) (y : {e : E // e ≠ k} → ZMod 2) (hjk : j ≠ k) :
    configProb p' y =
      (if y ⟨j, hjk⟩ = 1 then p' ⟨j, hjk⟩ else 1 - p' ⟨j, hjk⟩) *
      ∏ e ∈ (univ.erase k).erase j,
        (if h : e ≠ k then (if y ⟨e, h⟩ = 1 then p' ⟨e, h⟩ else 1 - p' ⟨e, h⟩) else 1) := by
  unfold configProb
  rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨j, hjk⟩ : {e : E // e ≠ k}))]
  congr 1
  refine Finset.prod_nbij (fun e => e.1) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_erase] at he ⊢
    refine ⟨fun h => he.1 (Subtype.ext h), mem_erase.mpr ⟨e.2, mem_univ e.1⟩⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro e he
    rw [mem_coe, mem_erase] at he
    have hek : e ≠ k := (mem_erase.mp he.2).1
    refine ⟨⟨e, hek⟩, mem_coe.mpr (mem_erase.mpr ⟨fun h => he.1 (congrArg Subtype.val h), mem_univ _⟩), rfl⟩
  · intro e _
    simp [e.2]

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] :
    (∀ A B : Set Ω, MeasurableSet A → MeasurableSet B → IndepSet A B μ →
        μ.real ((A \ B) ∪ (B \ A)) = μ.real A * (1 - μ.real B) + μ.real B * (1 - μ.real A)) ∧
    (∀ (M : DEM D E), M.IsValid → ∀ j k : E, j ≠ k → (∀ d, M.check d j = M.check d k) →
        ∀ s : D → ZMod 2,
          M.syndromeLaw s =
            DEM.syndromeLaw
              (⟨M.check.submatrix id (Subtype.val : {e : E // e ≠ k} → E),
                fun e => if e.1 = j then pComb (M.prior j) (M.prior k) else M.prior e.1⟩ :
                DEM D {e : E // e ≠ k}) s) := by
  constructor
  · intro A B hA hB hind
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx1.2 hx2.1
    rw [measureReal_union hdisj (hB.diff hA)]
    have hA_eq : A = (A \ B) ∪ (A ∩ B) := by ext x; simp
    have hB_eq : B = (B \ A) ∪ (A ∩ B) := by ext x; simp; tauto
    have hA_disj : Disjoint (A \ B) (A ∩ B) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact hx1.2 hx2.2
    have hB_disj : Disjoint (B \ A) (A ∩ B) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact hx1.2 hx2.1
    have hμA : μ.real A = μ.real (A \ B) + μ.real (A ∩ B) := by
      conv_lhs => rw [hA_eq]
      exact measureReal_union hA_disj (hA.inter hB)
    have hμB : μ.real B = μ.real (B \ A) + μ.real (A ∩ B) := by
      conv_lhs => rw [hB_eq]
      exact measureReal_union hB_disj (hA.inter hB)
    have hAB : μ.real (A ∩ B) = μ.real A * μ.real B := by
      simp only [Measure.real]
      rw [hind.measure_inter_eq_mul, ENNReal.toReal_mul]
    linarith
  · intro M _ j k hjk hcol s
    let E' := {e : E // e ≠ k}
    let M' : DEM D E' :=
      ⟨M.check.submatrix id (Subtype.val : E' → E),
       fun e => if e.1 = j then pComb (M.prior j) (M.prior k) else M.prior e.1⟩
    let π : (E → ZMod 2) → (E' → ZMod 2) :=
      fun x e => if e.1 = j then x j + x k else x e.1
    let lift : (E' → ZMod 2) → ZMod 2 → (E → ZMod 2) :=
      fun y b e => if h : e = k then b else if e = j then y ⟨j, hjk⟩ + b else y ⟨e, h⟩
    have hmul : ∀ x : E → ZMod 2, M'.check.mulVec (π x) = M.check.mulVec x := by
      intro x
      funext d
      simp only [Matrix.mulVec, dotProduct, M', Matrix.submatrix_apply, id_eq]
      rw [← Finset.add_sum_erase univ _ (mem_univ (⟨j, hjk⟩ : E'))]
      rw [← Finset.add_sum_erase univ _ (mem_univ k)]
      have hj_mem : j ∈ univ.erase k := mem_erase.mpr ⟨hjk, mem_univ j⟩
      rw [← Finset.add_sum_erase (univ.erase k) _ hj_mem]
      have hrest :
          ∑ e ∈ univ.erase (⟨j, hjk⟩ : E'), M.check d e.1 * π x e =
            ∑ e ∈ (univ.erase k).erase j, M.check d e * x e := by
        refine Finset.sum_nbij (fun e => e.1) ?_ ?_ ?_ ?_
        · intro e he
          rw [mem_erase] at he ⊢
          exact ⟨fun h => he.1 (Subtype.ext h), mem_erase.mpr ⟨e.2, mem_univ e.1⟩⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro e he
          rw [mem_coe, mem_erase] at he
          have hek : e ≠ k := (mem_erase.mp he.2).1
          exact ⟨⟨e, hek⟩, mem_coe.mpr (mem_erase.mpr ⟨fun h => he.1 (congrArg Subtype.val h), mem_univ _⟩), rfl⟩
        · intro e he
          have hej : e.1 ≠ j := fun h => (mem_erase.mp he).1 (Subtype.ext h)
          simp [π, hej]
      rw [hrest, hcol d]
      simp only [π, ↓reduceIte]
      ring
    have hπ_lift : ∀ y b, π (lift y b) = y := by
      intro y b
      funext ⟨e, hek⟩
      by_cases hej : e = j
      · subst hej
        simp only [π, lift, ↓reduceIte, ↓reduceDIte, hjk]
        rw [add_assoc, CharTwo.add_self_eq_zero b, add_zero]
      · simp [π, lift, hej, hek]
    have hlift_ne : ∀ y, lift y 0 ≠ lift y 1 := by
      intro y h
      have := congr_fun h k
      simp [lift] at this
    have hfiber : ∀ y : E' → ZMod 2,
        univ.filter (fun x => M.check.mulVec x = s ∧ π x = y) =
          if M'.check.mulVec y = s then {lift y 0, lift y 1} else ∅ := by
      intro y
      by_cases hys : M'.check.mulVec y = s
      · rw [if_pos hys]
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩
          rcases zmod2_cases (x k) with hxk | hxk
          · left
            funext e
            by_cases hek : e = k
            · subst hek; simp [lift, hxk]
            · by_cases hej : e = j
              · subst hej; simp [lift, π, hjk, hxk]
              · simp [lift, π, hek, hej]
          · right
            funext e
            by_cases hek : e = k
            · subst hek; simp [lift, hxk]
            · by_cases hej : e = j
              · subst hej
                simp only [lift, π, hjk, ↓reduceIte, ↓reduceDIte, hxk]
                rw [add_assoc, CharTwo.add_self_eq_zero (1 : ZMod 2), add_zero]
              · simp [lift, π, hek, hej]
        · rintro (rfl | rfl)
          · exact ⟨by rw [← hmul, hπ_lift, hys], hπ_lift y 0⟩
          · exact ⟨by rw [← hmul, hπ_lift, hys], hπ_lift y 1⟩
      · rw [if_neg hys]
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨hxs, rfl⟩
        exact hys (by rw [hmul, hxs])
    have hsum_fiber : ∀ y : E' → ZMod 2,
        configProb M.prior (lift y 0) + configProb M.prior (lift y 1) = configProb M'.prior y := by
      intro y
      rw [configProb_split_two M.prior (lift y 0) hjk,
          configProb_split_two M.prior (lift y 1) hjk,
          configProb_subtype_split M'.prior y hjk]
      have hprod0 :
          ∏ e ∈ (univ.erase k).erase j, (if lift y 0 e = 1 then M.prior e else 1 - M.prior e) =
            ∏ e ∈ (univ.erase k).erase j,
              (if h : e ≠ k then (if y ⟨e, h⟩ = 1 then M'.prior ⟨e, h⟩ else 1 - M'.prior ⟨e, h⟩) else 1) := by
        refine Finset.prod_congr rfl (fun e he => ?_)
        have hej : e ≠ j := (mem_erase.mp he).1
        have hek : e ≠ k := (mem_erase.mp (mem_erase.mp he).2).1
        simp [lift, M', hej, hek]
      have hprod1 :
          ∏ e ∈ (univ.erase k).erase j, (if lift y 1 e = 1 then M.prior e else 1 - M.prior e) =
            ∏ e ∈ (univ.erase k).erase j,
              (if h : e ≠ k then (if y ⟨e, h⟩ = 1 then M'.prior ⟨e, h⟩ else 1 - M'.prior ⟨e, h⟩) else 1) := by
        refine Finset.prod_congr rfl (fun e he => ?_)
        have hej : e ≠ j := (mem_erase.mp he).1
        have hek : e ≠ k := (mem_erase.mp (mem_erase.mp he).2).1
        simp [lift, M', hej, hek]
      rw [hprod0, hprod1]
      have h0k : lift y 0 k = 0 := by simp [lift]
      have h1k : lift y 1 k = 1 := by simp [lift]
      have h0j : lift y 0 j = y ⟨j, hjk⟩ := by simp [lift, hjk]
      have h1j : lift y 1 j = y ⟨j, hjk⟩ + 1 := by simp [lift, hjk]
      rw [h0k, h1k, h0j, h1j]
      simp only [M', ↓reduceIte, zero_ne_one]
      rcases zmod2_cases (y ⟨j, hjk⟩) with hyj | hyj
      · rw [hyj]
        simp only [zero_ne_one, ↓reduceIte, zero_add, pComb]
        ring
      · rw [hyj]
        have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        rw [h11]
        simp only [↓reduceIte, zero_ne_one, pComb]
        ring
    unfold DEM.syndromeLaw
    rw [← Finset.sum_fiberwise_of_maps_to (g := π)
      (t := univ.filter (fun y : E' → ZMod 2 => M'.check.mulVec y = s))
      (fun x hx => by
        rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, by rw [hmul, hx.2]⟩)]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hys : M'.check.mulVec y = s := (mem_filter.mp hy).2
    have hfilt :
        (univ.filter (fun x => M.check.mulVec x = s)).filter (fun x => π x = y) =
          {lift y 0, lift y 1} := by
      rw [Finset.filter_filter, hfiber y, if_pos hys]
    rw [hfilt, Finset.sum_pair (hlift_ne y), hsum_fiber y]
