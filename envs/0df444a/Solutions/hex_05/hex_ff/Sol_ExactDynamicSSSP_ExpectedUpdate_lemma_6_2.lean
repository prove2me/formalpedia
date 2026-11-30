-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:14:16.360858+00:00
-- url     : https://prove2.me/submissions/b22bc251-e1a1-446b-b4a4-7358c4b76919

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.S62

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (anc par x k).bind par := rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (k m : ℕ) :
    anc par x (k + m) = (anc par x k).bind (fun y => anc par y m) := by
  induction m with
  | zero => cases anc par x k <;> simp [anc]
  | succ m ih =>
    rw [← Nat.add_assoc, anc_succ, ih]
    cases anc par x k <;> rfl

theorem anc_none_mono (par : Fin n → Option (Fin n)) (x : Fin n) {k j : ℕ}
    (h : anc par x k = none) (hkj : k ≤ j) : anc par x j = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [anc_add, h]; rfl

theorem anc_isSome_of_le (par : Fin n → Option (Fin n)) (x : Fin n) {k j : ℕ}
    (h : (anc par x j).isSome) (hkj : k ≤ j) : (anc par x k).isSome := by
  by_contra hc
  rw [Option.not_isSome_iff_eq_none] at hc
  rw [anc_none_mono par x hc hkj] at h
  simp at h

theorem treeDepth_spec (par : Fin n → Option (Fin n)) (s x : Fin n)
    (h : ∃ k, anc par x k = some s) : anc par x (treeDepth par s x) = some s :=
  Nat.sInf_mem (s := {k | anc par x k = some s}) h

theorem treeDepth_le (par : Fin n → Option (Fin n)) (s x : Fin n) {k : ℕ}
    (h : anc par x k = some s) : treeDepth par s x ≤ k :=
  Nat.sInf_le (s := {k | anc par x k = some s}) h

theorem anc_ne_of_lt_treeDepth (par : Fin n → Option (Fin n)) (s x : Fin n) {k : ℕ}
    (h : k < treeDepth par s x) : anc par x k ≠ some s := by
  intro hk; exact absurd (treeDepth_le par s x hk) (Nat.not_le.mpr h)

theorem treeDepth_eq_zero_of_not (par : Fin n → Option (Fin n)) (s x : Fin n)
    (h : ¬ ∃ k, anc par x k = some s) : treeDepth par s x = 0 := by
  have : {k | anc par x k = some s} = ∅ := by
    ext k; exact ⟨fun hk => (h ⟨k, hk⟩).elim, fun hk => hk.elim⟩
  unfold treeDepth; rw [this, Nat.sInf_empty]

/-- Beyond the root the ancestor chain is `none`. -/
theorem anc_none_of_gt (par : Fin n → Option (Fin n)) (s x : Fin n) (hs : par s = none)
    {d k : ℕ} (hd : anc par x d = some s) (hk : d < k) : anc par x k = none := by
  have h1 : anc par x (d + 1) = none := by rw [anc_succ, hd]; exact hs
  exact anc_none_mono par x h1 hk

/-- Ancestors strictly below the depth are distinct. -/
theorem anc_injOn (par : Fin n → Option (Fin n)) (s x : Fin n) (hs : par s = none)
    {d i j : ℕ} (hd : anc par x d = some s) (hi : i ≤ d) (hj : j ≤ d)
    (hij : anc par x i = anc par x j) : i = j := by
  wlog hlt : i < j generalizing i j
  · rcases Nat.lt_or_ge j i with h | h
    · exact (this hj hi hij.symm h).symm
    · omega
  have e1 : anc par x (i + (d - i)) = anc par x (j + (d - i)) := by
    rw [anc_add, anc_add, hij]
  rw [Nat.add_sub_cancel' hi, hd] at e1
  rw [anc_none_of_gt par s x hs hd (by omega)] at e1
  exact absurd e1.symm (by simp)

open Classical in
/-- The tree-arc heads whose subtree contains `x` are exactly `treeDepth x` many. -/
theorem card_heads_eq_treeDepth {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) (x : Fin n) :
    (Finset.univ.filter fun v => (par v).isSome ∧ ∃ k, anc par x k = some v).card =
      treeDepth par s x := by
  by_cases hx : ∃ k, anc par x k = some s
  · set d := treeDepth par s x
    have hd : anc par x d = some s := treeDepth_spec par s x hx
    have hsome : ∀ k, k ≤ d → (anc par x k).isSome := fun k hk =>
      anc_isSome_of_le par x (by rw [hd]; rfl) hk
    have heq : (Finset.univ.filter fun v => (par v).isSome ∧ ∃ k, anc par x k = some v) =
        (Finset.range d).image (fun k => (anc par x k).getD x) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hv, k, hk⟩
        have hkd : k ≤ d := by
          by_contra hc
          rw [anc_none_of_gt par s x hT.src_none hd (Nat.lt_of_not_le hc)] at hk
          exact absurd hk (by simp)
        have hkd' : k ≠ d := by
          rintro rfl
          rw [hd] at hk; cases hk; rw [hT.src_none] at hv; simp at hv
        exact ⟨k, by omega, by rw [hk]; rfl⟩
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome k hk.le)
        rw [hw]
        refine ⟨?_, k, hw⟩
        have := hsome (k + 1) hk
        rwa [anc_succ, hw] at this
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hsome i hi.le)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome j hj.le)
    simp only [ha, hb, Option.getD_some] at hij
    subst hij
    exact anc_injOn par s x hT.src_none hd hi.le hj.le (ha.trans hb.symm)
  · rw [treeDepth_eq_zero_of_not par s x hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro v - ⟨hv, k, hk⟩
    have hvs : v ≠ s := by rintro rfl; rw [hT.src_none] at hv; simp at hv
    have hdist : G.dist s v ≠ ⊤ := by
      intro h; have := (hT.none_iff v).mpr (Or.inr h); rw [this] at hv; simp at hv
    obtain ⟨m, hm⟩ := hT.reaches_src v hdist
    exact hx ⟨k + m, by rw [anc_add, hk]; exact hm⟩

/-- A sum over arcs of a function supported on tree arcs is a sum over tree-arc heads. -/
theorem tree_arc_sum {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) (F : Fin n → ℕ) :
    ∑ e ∈ G.arcs, (if par e.2 = some e.1 then F e.2 else 0) =
      ∑ v, (if (par v).isSome then F v else 0) := by
  rw [Finset.sum_subset (Finset.subset_univ G.arcs)]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : par v with
    | none => simp [h]
    | some w => simp [h, Finset.sum_ite_eq]
  · rintro ⟨u, v⟩ - he
    split_ifs with h
    · exfalso; apply he
      obtain ⟨w, hw, -⟩ := hT.tight v u h
      show (u, v) ∈ Finset.univ.filter _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by unfold WDigraph.Adj; rw [hw]; rfl⟩
    · rfl

open Classical in
theorem subtree_of_isSome (s : Fin n) (par : Fin n → Option (Fin n)) {v : Fin n}
    (hv : (par v).isSome) :
    subtree s par v = Finset.univ.filter fun x => ∃ k, anc par x k = some v := by
  unfold subtree; rw [if_pos (Or.inr hv)]

/-- Subtree double counting: `Σ_{tree arcs (u,v)} Σ_{x ∈ SPT_v} a_x = Σ_x a_x H_x`. -/
theorem subtree_double_count {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) (a : Fin n → ℕ) :
    ∑ e ∈ G.arcs, (if par e.2 = some e.1 then ∑ x ∈ subtree s par e.2, a x else 0) =
      ∑ x, a x * treeDepth par s x := by
  classical
  rw [tree_arc_sum hT (fun v => ∑ x ∈ subtree s par v, a x)]
  have h1 : ∀ v, (if (par v).isSome then ∑ x ∈ subtree s par v, a x else 0) =
      ∑ x, (if (par v).isSome ∧ ∃ k, anc par x k = some v then a x else 0) := by
    intro v
    by_cases hv : (par v).isSome
    · rw [if_pos hv, subtree_of_isSome s par hv, Finset.sum_filter]
      simp [hv]
    · simp [hv]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_heads_eq_treeDepth hT x, mul_comm]

theorem arcAverage_eq {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) (a : Fin n → ℕ) (φ : Fin n × Fin n → ℕ)
    (hφ : ∀ e, φ e = if par e.2 = some e.1 then ∑ x ∈ subtree s par e.2, a x else 0) :
    arcAverage G φ = (G.numArcs : ℝ≥0∞)⁻¹ * ∑ x, (a x : ℝ≥0∞) * (treeDepth par s x : ℝ≥0∞) := by
  unfold arcAverage
  congr 1
  rw [← Nat.cast_sum]
  simp_rw [hφ]
  rw [subtree_double_count hT a]
  push_cast; rfl

end ExactDynamicSSSP.ExpectedUpdate.S62

theorem solution {n : ℕ} (G : ExactDynamicSSSP.ExpectedUpdate.WDigraph n) (s : Fin n)
    (par : Fin n → Option (Fin n))
    (hT : ExactDynamicSSSP.ExpectedUpdate.IsSPT G s par) (hj : 1 ≤ G.numArcs) :
    ExactDynamicSSSP.ExpectedUpdate.arcAverage G (ExactDynamicSSSP.ExpectedUpdate.subtreeSize s par) =
        (G.numArcs : ℝ≥0∞)⁻¹ * ∑ x, (ExactDynamicSSSP.ExpectedUpdate.treeDepth par s x : ℝ≥0∞) ∧
    ExactDynamicSSSP.ExpectedUpdate.arcAverage G (ExactDynamicSSSP.ExpectedUpdate.subtreeOut G s par) =
        (G.numArcs : ℝ≥0∞)⁻¹ * ∑ x, (G.outDeg x : ℝ≥0∞) *
          (ExactDynamicSSSP.ExpectedUpdate.treeDepth par s x : ℝ≥0∞) ∧
    ExactDynamicSSSP.ExpectedUpdate.arcAverage G (ExactDynamicSSSP.ExpectedUpdate.subtreeIn G s par) =
        (G.numArcs : ℝ≥0∞)⁻¹ * ∑ x, (G.inDeg x : ℝ≥0∞) *
          (ExactDynamicSSSP.ExpectedUpdate.treeDepth par s x : ℝ≥0∞) := by
  refine ⟨?_, ?_, ?_⟩
  · have := ExactDynamicSSSP.ExpectedUpdate.S62.arcAverage_eq hT (fun _ => 1)
      (ExactDynamicSSSP.ExpectedUpdate.subtreeSize s par) (fun e => by
      simp [ExactDynamicSSSP.ExpectedUpdate.subtreeSize])
    simpa using this
  · exact ExactDynamicSSSP.ExpectedUpdate.S62.arcAverage_eq hT _ _ (fun e => rfl)
  · exact ExactDynamicSSSP.ExpectedUpdate.S62.arcAverage_eq hT _ _ (fun e => rfl)
