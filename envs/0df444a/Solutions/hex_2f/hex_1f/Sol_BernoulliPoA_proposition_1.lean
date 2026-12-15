-- Prove2me | solution 1 for BernoulliPoA.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:11:39.64877+00:00
-- url     : https://prove2.me/submissions/122cde6f-ccb1-4593-9aa9-3580f2a0bead

import Mathlib
import Definitions.hex_42.hex_98.Def_CongestionPoA_AsymSum_Model
import Definitions.hex_24.hex_fd.Def_BernoulliPoA_expCost
import Definitions.hex_43.hex_6f.Def_BernoulliPoA_expPotential
import Definitions.hex_53.hex_f5.Def_BernoulliPoA_IsBNE
open CongestionPoA.AsymSum
open BernoulliPoA

section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- load decomposition: other players plus own indicator -/
lemma P1_load_eq (A : ι → Finset E) (i : ι) (e : E) :
    load A e = (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card + (if e ∈ A i then 1 else 0) := by
  unfold load
  have h : Finset.univ.filter (fun j => e ∈ A j) =
      Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j) ∪ (if e ∈ A i then {i} else ∅) := by
    ext j
    by_cases hj : j = i
    · subst hj; by_cases he : e ∈ A j <;> simp [he]
    · by_cases he : e ∈ A i <;> simp [he, hj]
  rw [h, Finset.card_union_of_disjoint]
  · by_cases he : e ∈ A i <;> simp [he]
  · by_cases he : e ∈ A i <;> simp [he]

lemma P1_others_update (A : ι → Finset E) (i : ι) (S : Finset E) (e : E) :
    (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ Function.update A i S j)) =
      (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)) := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, Function.update_of_ne hj]

lemma P1_rosenthal (G : CongestionGame ι E) (A : ι → Finset E) (i : ι) (S : Finset E) :
    cost G (Function.update A i S) i - cost G A i =
      (∑ e, ∑ k ∈ Finset.Icc 1 (load (Function.update A i S) e), G.latency e k) -
        ∑ e, ∑ k ∈ Finset.Icc 1 (load A e), G.latency e k := by
  set L : E → ℕ := fun e => (Finset.univ.filter (fun j => j ≠ i ∧ e ∈ A j)).card with hL
  have hpot : ∀ (B : ι → Finset E), (∀ e, load B e = L e + (if e ∈ B i then 1 else 0)) →
      (∑ e, ∑ k ∈ Finset.Icc 1 (load B e), G.latency e k) =
        (∑ e, ∑ k ∈ Finset.Icc 1 (L e), G.latency e k) + cost G B i := by
    intro B hB
    unfold cost
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ B i)
      (fun e => ∑ k ∈ Finset.Icc 1 (load B e), G.latency e k)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ B i)
      (fun e => ∑ k ∈ Finset.Icc 1 (L e), G.latency e k)]
    have h1 : ∑ e ∈ Finset.univ.filter (fun e => e ∈ B i),
        ∑ k ∈ Finset.Icc 1 (load B e), G.latency e k =
        ∑ e ∈ Finset.univ.filter (fun e => e ∈ B i),
          ((∑ k ∈ Finset.Icc 1 (L e), G.latency e k) + G.latency e (load B e)) := by
      apply Finset.sum_congr rfl
      intro e he
      have he' : e ∈ B i := (Finset.mem_filter.mp he).2
      rw [hB e, if_pos he', Finset.sum_Icc_succ_top (by omega)]
    have h2 : ∑ e ∈ Finset.univ.filter (fun e => ¬ e ∈ B i),
        ∑ k ∈ Finset.Icc 1 (load B e), G.latency e k =
        ∑ e ∈ Finset.univ.filter (fun e => ¬ e ∈ B i),
          (∑ k ∈ Finset.Icc 1 (L e), G.latency e k) := by
      apply Finset.sum_congr rfl
      intro e he
      have he' : ¬ e ∈ B i := (Finset.mem_filter.mp he).2
      rw [hB e, if_neg he', add_zero]
    rw [h1, h2, Finset.sum_add_distrib]
    have h3 : (Finset.univ.filter (fun e => e ∈ B i)) = B i := by ext e; simp
    rw [h3]; ring
  have hA := hpot A (fun e => P1_load_eq A i e)
  have hU := hpot (Function.update A i S) (fun e => by
    rw [P1_load_eq (Function.update A i S) i e, P1_others_update])
  rw [hA, hU]; ring

lemma P1_restrict_update_mem (s : ι → Finset E) (i : ι) (S : Finset E) (I : Finset ι) (hi : i ∈ I) :
    restrict (Function.update s i S) I = Function.update (restrict s I) i S := by
  funext j
  unfold restrict
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [Function.update_of_ne hj]

lemma P1_restrict_update_not_mem (s : ι → Finset E) (i : ι) (S : Finset E) (I : Finset ι) (hi : i ∉ I) :
    restrict (Function.update s i S) I = restrict s I := by
  funext j
  unfold restrict
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [Function.update_of_ne hj]

lemma P1_potential (G : CongestionGame ι E) (p : ι → ℝ) (s : ι → Finset E) (i : ι) (S : Finset E) :
    expCost G p (Function.update s i S) i - expCost G p s i =
        expPotential G p (Function.update s i S) - expPotential G p s := by
  unfold expCost expPotential
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Finset ι => i ∈ I)
    (fun I => weight p I * _ - weight p I * _)]
  have h0 : ∑ I ∈ Finset.univ.filter (fun I : Finset ι => ¬ i ∈ I),
      (weight p I * (∑ e, ∑ k ∈ Finset.Icc 1 (load (restrict (Function.update s i S) I) e), G.latency e k)
        - weight p I * ∑ e, ∑ k ∈ Finset.Icc 1 (load (restrict s I) e), G.latency e k) = 0 := by
    apply Finset.sum_eq_zero
    intro I hI
    rw [P1_restrict_update_not_mem s i S I (Finset.mem_filter.mp hI).2]; ring
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro I hI
  have hi := (Finset.mem_filter.mp hI).2
  rw [P1_restrict_update_mem s i S I hi, ← mul_sub, ← mul_sub, P1_rosenthal]

end

theorem solution {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (G : CongestionGame ι E) (p : ι → ℝ) (hne : ∀ i, (G.strategies i).Nonempty)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∀ s, IsProfile G s → ∀ i, ∀ S ∈ G.strategies i,
      expCost G p (Function.update s i S) i - expCost G p s i =
        expPotential G p (Function.update s i S) - expPotential G p s) ∧
    ∃ s, IsBNE G p s := by
  refine ⟨fun s _ i S _ => P1_potential G p s i S, ?_⟩
  have hne' : (Fintype.piFinset G.strategies).Nonempty := by
    rw [Fintype.piFinset_nonempty]; exact hne
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ (expPotential G p) hne'
  have hs' : IsProfile G s := fun i => (Fintype.mem_piFinset.mp hs) i
  refine ⟨s, hs', fun i S hS => ?_⟩
  have hu : Function.update s i S ∈ Fintype.piFinset G.strategies := by
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hS
    · rw [Function.update_of_ne hj]; exact hs' j
  have := hmin _ hu
  have h2 := P1_potential G p s i S
  linarith
