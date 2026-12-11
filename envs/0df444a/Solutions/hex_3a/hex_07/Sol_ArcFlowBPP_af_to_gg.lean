-- Prove2me | solution 1 for ArcFlowBPP.af_to_gg
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-11T00:02:51.455375+00:00
-- url     : https://prove2.me/submissions/8eb64df3-a9a1-46af-be9b-dfffda78339c

import Mathlib
import Definitions.hex_9f.hex_53.Def_ArcFlowBPP_LabelledGraph
import Definitions.hex_ea.hex_c0.Def_ArcFlowBPP_IsWalk
import Definitions.hex_75.hex_56.Def_ArcFlowBPP_IsAcyclic
import Definitions.hex_ef.hex_14.Def_ArcFlowBPP_IsArcFlowGraph
import Definitions.hex_98.hex_9f.Def_ArcFlowBPP_pattern
import Definitions.hex_21.hex_da.Def_ArcFlowBPP_pathPatterns
import Definitions.hex_c4.hex_22.Def_ArcFlowBPP_FlowConservation
import Definitions.hex_a5.hex_47.Def_ArcFlowBPP_labelFlow
import Definitions.hex_c6.hex_42.Def_ArcFlowBPP_ArcFlowFeasible
import Definitions.hex_60.hex_0d.Def_ArcFlowBPP_coverage
import Definitions.hex_ad.hex_99.Def_ArcFlowBPP_numRolls
import Definitions.hex_20.hex_81.Def_ArcFlowBPP_GGFeasible
import Theorems.hex_9b.hex_f5.Thm_ArcFlowBPP_flow_decomposition

open ArcFlowBPP

theorem afd_count_cons_sum {A : Type*} [Fintype A] [DecidableEq A] {R : Type*} [CommSemiring R]
    (a : A) (π : List A) (P : A → Prop) [DecidablePred P] :
    ∑ b ∈ Finset.univ.filter P, ((a :: π).count b : R) =
      ∑ b ∈ Finset.univ.filter P, (π.count b : R) + if P a then 1 else 0 := by
  have key : ∀ b, ((a :: π).count b : R) = (π.count b : R) + if b = a then 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb; simp [List.count_cons]
    · simp [hb, Ne.symm hb]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  by_cases hP : P a
  · rw [if_pos hP, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩) h
  · rw [if_neg hP]
    apply Finset.sum_eq_zero
    intro b hb
    have hbP := (Finset.mem_filter.1 hb).2
    have hne : b ≠ a := fun h => hP (h ▸ hbP)
    simp [hne]

theorem afd3_label_count {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommSemiring R] (G : LabelledGraph m V A) (i : Fin m) :
    ∀ π : List A, labelFlow G (fun a => (π.count a : R)) i = (pattern G π i : R)
  | [] => by simp [labelFlow, pattern]
  | a :: π => by
    have h1 := afd_count_cons_sum (R := R) a π (fun b => G.label b = some i)
    have h2 : pattern G (a :: π) i = pattern G π i + if G.label a = some i then 1 else 0 := by
      simp [pattern, List.countP_cons]
    have ih := afd3_label_count (R := R) G i π
    unfold labelFlow at ih ⊢
    rw [h1, h2]
    rw [ih]
    push_cast
    rfl

theorem afd3_numRolls_add {m : ℕ} {R : Type*} [AddCommMonoid R] (p : Fin m → ℕ) (c : R)
    (x : (Fin m → ℕ) →₀ R) : numRolls (Finsupp.single p c + x) = c + numRolls x := by
  unfold numRolls
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_single_index rfl]
  · intro _; rfl
  · intro _ _ _; rfl

theorem afd3_coverage_add {m : ℕ} {R : Type*} [Semiring R] (p : Fin m → ℕ) (c : R)
    (x : (Fin m → ℕ) →₀ R) (i : Fin m) :
    coverage (Finsupp.single p c + x) i = (p i : R) * c + coverage x i := by
  unfold coverage
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_single_index (mul_zero _)]
  · intro _; exact mul_zero _
  · intro _ _ _; exact mul_add _ _ _

theorem afd4_coverage_sum {m : ℕ} {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (g : ι → (Fin m → ℕ))
    (w : ι → R) (i : Fin m) :
    coverage (∑ j ∈ s, Finsupp.single (g j) (w j)) i = ∑ j ∈ s, w j * ((g j i : ℕ) : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coverage]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, afd3_coverage_add, ih]
    ring

theorem afd4_numRolls_sum {m : ℕ} {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (g : ι → (Fin m → ℕ))
    (w : ι → R) : numRolls (∑ j ∈ s, Finsupp.single (g j) (w j)) = ∑ j ∈ s, w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numRolls]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, afd3_numRolls_add, ih]

theorem afd4_label_sum {m : ℕ} {R : Type*} {V A : Type*} [CommSemiring R] [Fintype A] [DecidableEq A] [DecidableEq V]
    (G : LabelledGraph m V A) {ι : Type*} (s : Finset ι) (π : ι → List A) (w : ι → R) (i : Fin m) :
    labelFlow G (fun a => ∑ j ∈ s, w j * ((π j).count a : R)) i =
      ∑ j ∈ s, w j * (pattern G (π j) i : R) := by
  unfold labelFlow
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have h := afd3_label_count (R := R) G i (π j)
  unfold labelFlow at h
  rw [h]


theorem afd1_build {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (G : LabelledGraph m V A) {n : ℕ} (π : Fin n → List A) (w : Fin n → R)
    (hw : ∀ j, 0 ≤ w j) (hπ : ∀ j, IsWalk G G.s (π j) G.t) :
    ∃ x : (Fin m → ℕ) →₀ R, ↑x.support ⊆ pathPatterns G ∧ (∀ p, 0 ≤ x p) ∧
      (∀ i, coverage x i = ∑ j, w j * ((pattern G (π j) i : ℕ) : R)) ∧
      numRolls x = ∑ j, w j := by
  obtain ⟨x, hx⟩ : ∃ x : (Fin m → ℕ) →₀ R,
      x = ∑ j, Finsupp.single (pattern G (π j)) (w j) := ⟨_, rfl⟩
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hx] at hp
    have h1 := Finsupp.support_finsetSum (s := Finset.univ)
      (f := fun j => Finsupp.single (pattern G (π j)) (w j)) (Finset.mem_coe.1 hp)
    rw [Finset.mem_biUnion] at h1
    obtain ⟨j, _, hj⟩ := h1
    have hsing := Finsupp.support_single_subset hj
    rw [Finset.mem_singleton] at hsing
    simp only [pathPatterns, Set.mem_ofPred_eq]
    exact ⟨π j, hπ j, hsing.symm⟩
  · intro p
    rw [hx, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun j _ => by
      rw [Finsupp.single_apply]
      split_ifs <;> simp [hw j]
  · intro i
    rw [hx, afd4_coverage_sum]
  · rw [hx, afd4_numRolls_sum]

theorem solution {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V]
    (G : LabelledGraph m V A) (hG : IsArcFlowGraph G) (b : Fin m → ℕ) (J : Finset (Fin m)) :
    (∀ (f : A → ℕ) (z : ℕ), ArcFlowFeasible ℕ G b J f z →
      ∃ x : (Fin m → ℕ) →₀ ℕ, GGFeasible ℕ (pathPatterns G) b x ∧ numRolls x = z) ∧
    (∀ (f : A → ℝ) (z : ℝ), ArcFlowFeasible ℝ G b J f z →
      ∃ x : (Fin m → ℕ) →₀ ℝ, GGFeasible ℝ (pathPatterns G) b x ∧ numRolls x = z) := by
  classical
  constructor
  · intro f z hfeas
    unfold ArcFlowFeasible at hfeas
    obtain ⟨hc, h19, h20, _, _⟩ := hfeas
    obtain ⟨n, π, w, hπ, hsum, hz⟩ := (flow_decomposition G hG).2 f z hc
    have hfeq : f = fun a => ∑ j, w j * (π j).count a := funext hsum
    obtain ⟨x, hs, hnn, hcov, hroll⟩ :=
      afd1_build G π w (fun _ => Nat.zero_le _) hπ
    refine ⟨x, ?_, ?_⟩
    · have hfl : ∀ i, labelFlow G f i = ∑ j, w j * (pattern G (π j) i : ℕ) := by
        intro i
        rw [hfeq]
        exact afd4_label_sum G Finset.univ π w i
      have hle : ∀ i, b i ≤ labelFlow G f i := by
        intro i
        by_cases hi : i ∈ J
        · exact (h20 i hi).ge
        · exact h19 i hi
      unfold GGFeasible
      refine ⟨hs, fun i => ?_, hnn⟩
      rw [hcov i]
      have h := hle i
      rw [hfl i] at h
      exact h
    · rw [hroll, hz]
  · intro f z hfeas
    unfold ArcFlowFeasible at hfeas
    obtain ⟨hc, h19, h20, _, hnn⟩ := hfeas
    obtain ⟨n, π, w, hπ, hw, hsum, hz⟩ := (flow_decomposition G hG).1 f z hnn hc
    have hfeq : f = fun a => ∑ j, w j * ((π j).count a : ℝ) := funext hsum
    obtain ⟨x, hs, hnn', hcov, hroll⟩ := afd1_build G π w hw hπ
    refine ⟨x, ?_, ?_⟩
    · have hfl : ∀ i, labelFlow G f i = ∑ j, w j * (pattern G (π j) i : ℝ) := by
        intro i
        rw [hfeq]
        exact afd4_label_sum G Finset.univ π w i
      have hle : ∀ i, (b i : ℝ) ≤ labelFlow G f i := by
        intro i
        by_cases hi : i ∈ J
        · exact (h20 i hi).ge
        · exact h19 i hi
      unfold GGFeasible
      refine ⟨hs, fun i => ?_, hnn'⟩
      rw [hcov i]
      have h := hle i
      rw [hfl i] at h
      exact h
    · rw [hroll, hz]
