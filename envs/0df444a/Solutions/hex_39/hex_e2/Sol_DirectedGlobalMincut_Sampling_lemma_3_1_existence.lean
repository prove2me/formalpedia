-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.lemma_3_1_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:07:00.546389+00:00
-- url     : https://prove2.me/submissions/15dc53f2-4147-4713-93bb-b478af730c08

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2
import Theorems.hex_c4.hex_c2.Thm_DirectedGlobalMincut_Sampling_flow_rounding_existence

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace EX

variable {n m : ℕ}

lemma balance_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (adj : V → V → Prop)
    (hH : H.graph = ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => adj a.1 a.2)⟩)
    (g : V × V → ℝ) (v : V) :
    balance H g v = (∑ u, if adj u v then g (u, v) else 0) -
      ∑ w, if adj v w then g (v, w) else 0 := by
  unfold balance
  rw [hH]
  simp only [Finset.filter_filter, Finset.sum_filter]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single v]
    · apply Finset.sum_congr rfl; intro w _; simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro w _; simp [hb]
    · simp

lemma warm_graph (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph =
      ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => warmAdj G r T a.1 a.2)⟩ := by
  unfold warmNetwork; congr

lemma bal_s (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (v : {v : Fin n // v ≠ r}) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val),
      g (.inl v, .inr (.inl e)) = 1 := by
  have h := hg.2.2 (.inl v)
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [← h, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ G.arcs)]
  · apply Finset.sum_congr rfl; intro e he; simp [he]
  · intro e _ he; simp [he]

lemma proj_eq (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (e : Fin m) :
    warmProjection G r T g e = ∑ v : {v : Fin n // v ≠ r},
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0) := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · rw [dif_pos h, Finset.sum_eq_single ⟨G.head e, h⟩]
    · by_cases he : e ∈ G.arcs
      · simp [he]
      · rw [if_neg (by tauto)]
        apply hg.2.1
        rw [warm_graph]
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact he hmem.2.1
    · intro b _ hb
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact hb (Subtype.ext h2.symm)
    · simp
  · rw [dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact v.2 (h2 ▸ (not_not.mp h))

lemma proj_sum (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g) :
    ∑ e, warmProjection G r T g e = ((n - 1 : ℕ) : ℝ) := by
  simp_rw [proj_eq G r T q g hg]
  rw [Finset.sum_comm]
  have : ∀ v : {v : Fin n // v ≠ r}, (∑ e : Fin m,
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0)) = 1 := by
    intro v
    rw [← bal_s G r T q g hg v, Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ G.arcs)]
    · apply Finset.sum_congr rfl; intro e he; simp [he]
    · intro e _ he; simp [he]
  simp_rw [this]
  simp [Fintype.card_subtype_compl]

lemma proj_lin (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) {k : ℕ} (c : Fin k → ℝ)
    (gi : Fin k → (WarmNode r T × WarmNode r T) → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hm : ∀ a, ∑ i, c i * gi i a = g a) (e : Fin m) :
    ∑ i, c i * warmProjection G r T (gi i) e = warmProjection G r T g e := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · simp only [dif_pos h]; exact hm _
  · simp [dif_neg h]

theorem lemma_3_1_existence (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, ∑ e, f i e = n - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S) ∧
      ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e := by
  obtain ⟨hq0, x, hx, hxq⟩ := hq
  obtain ⟨g, hgF, hgx⟩ := claim_4_2 G r T hT q x hq0 hx hxq
  obtain ⟨k, c, gi, hc0, hc1, hgi, hmean⟩ := flow_rounding_existence (warmNetwork G r T q) g hgF.1
  let gr : Fin k → (WarmNode r T × WarmNode r T) → ℝ := fun i a => (gi i a : ℝ)
  have hgr : ∀ i, DemandFlow (warmNetwork G r T q) (gr i) := fun i => (hgi i).1
  let f : Fin k → Fin m → ℕ := fun i e =>
    (if h : G.head e ≠ r then gi i (.inl ⟨G.head e, h⟩, .inr (.inl e)) else 0).toNat
  have hf : ∀ i e, (f i e : ℝ) = warmProjection G r T (gr i) e := by
    intro i e
    simp only [f, warmProjection, gr]
    by_cases h : G.head e ≠ r
    · simp only [dif_pos h]
      have h0 : (0 : ℝ) ≤ (gi i (.inl ⟨G.head e, h⟩, .inr (.inl e)) : ℝ) := (hgr i).1 _
      have h0' : 0 ≤ gi i (.inl ⟨G.head e, h⟩, .inr (.inl e)) := by exact_mod_cast h0
      rw [show ((gi i (.inl ⟨G.head e, h⟩, .inr (.inl e))).toNat : ℝ) =
        ((gi i (.inl ⟨G.head e, h⟩, .inr (.inl e))).toNat : ℤ) by norm_cast]
      rw [Int.toNat_of_nonneg h0']
    · simp [dif_neg h]
  refine ⟨k, c, f, hc0, hc1, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · have h1 := proj_sum G r T q (gr i) (hgr i)
      simp_rw [← hf i] at h1
      exact_mod_cast h1
    · intro S hS
      have h2 := claim_4_1 G r T hT q (gr i) (hgr i) S hS
      simp_rw [← hf i] at h2
      exact h2
  · intro e
    simp_rw [hf]
    rw [proj_lin G r T c gr g hmean e, hgx]
    exact hxq e

end EX

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, ∑ e, f i e = n - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S) ∧
      ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e :=
  EX.lemma_3_1_existence G r T hT q hq
