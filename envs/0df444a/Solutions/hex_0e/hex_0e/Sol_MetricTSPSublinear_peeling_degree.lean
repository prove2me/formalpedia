-- Prove2me | solution 1 for MetricTSPSublinear.peeling_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:53:13.271977+00:00
-- url     : https://prove2.me/submissions/5d883da4-85c9-48b7-80a7-fe66f823e9d3

import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

namespace MTSPPEEL

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

lemma X_subset_step (s : PState W) (u : W) : s.X ⊆ (step G s u).X := by
  unfold step; split_ifs
  · exact Subset.rfl
  · exact subset_union_left

lemma X_subset_runFrom : ∀ (T : ℕ) (s : PState W) (f : Fin T → W), s.X ⊆ (runFrom G T s f).X
  | 0, _, _ => Subset.rfl
  | T + 1, s, f => (X_subset_step G s (f 0)).trans (X_subset_runFrom T _ _)

/-- `v` is outside `X` and has more than `Δ` neighbours outside `X` (degree `> Δ` in `G ∖ X`). -/
def Heavy (Δ : ℕ) (v : W) (s : PState W) : Prop := v ∉ s.X ∧ Δ < (nbr G v \ s.X).card

lemma heavy_anti {Δ : ℕ} {v : W} {s t : PState W} (hst : s.X ⊆ t.X) (h : Heavy G Δ v t) : Heavy G Δ v s :=
  ⟨fun hv => h.1 (hst hv), h.2.trans_le (card_le_card (sdiff_subset_sdiff Subset.rfl hst))⟩

/-- Sampling a neighbour of `v` outside `X` removes `v`. -/
lemma mem_step_of_nbr {s : PState W} {v u : W} (hu : u ∈ nbr G v \ s.X) : v ∈ (step G s u).X := by
  rw [mem_sdiff] at hu
  unfold step
  rw [if_neg hu.2]
  have hvu : G.Adj u v := (mem_filter.1 hu.1).2.symm
  exact mem_union_right _ (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hvu⟩))

lemma heavy_runFrom_imp (Δ : ℕ) (v : W) (T : ℕ) (s : PState W) (f : Fin T → W)
    (h : Heavy G Δ v (runFrom G T s f)) : Heavy G Δ v s :=
  heavy_anti G (X_subset_runFrom G T s f) h

open scoped Classical in
/-- **Survival bound.** Out of the `|W|^T` sample tuples, at most `(|W| − (Δ+1))^T` leave `v` heavy. -/
theorem heavy_count (Δ : ℕ) (v : W) : ∀ (T : ℕ) (s : PState W),
    ∑ f : Fin T → W, (if Heavy G Δ v (runFrom G T s f) then 1 else 0) ≤
      (Fintype.card W - (Δ + 1)) ^ T
  | 0, s => by
    rw [Fintype.sum_unique]; split_ifs <;> simp
  | T + 1, s => by
    set K := Fintype.card W - (Δ + 1)
    rw [sum_fin_succ]
    simp only [runFrom, Fin.cons_zero, Fin.tail_cons]
    by_cases hs : Heavy G Δ v s
    · set A := nbr G v \ s.X
      have hA : ∀ u ∈ A, ∑ f' : Fin T → W,
          (if Heavy G Δ v (runFrom G T (step G s u) f') then 1 else 0) = 0 := by
        intro u hu
        refine sum_eq_zero fun f' _ => if_neg fun h => ?_
        exact (heavy_runFrom_imp G Δ v T _ f' h).1 (mem_step_of_nbr G hu)
      rw [← sum_sdiff (subset_univ A), sum_eq_zero hA, add_zero]
      calc ∑ u ∈ univ \ A, ∑ f' : Fin T → W,
            (if Heavy G Δ v (runFrom G T (step G s u) f') then 1 else 0)
          ≤ (univ \ A).card • K ^ T := sum_le_card_nsmul _ _ _ fun u _ => heavy_count Δ v T _
        _ ≤ K • K ^ T := by
            refine Nat.mul_le_mul_right _ ?_
            rw [card_univ_sdiff]
            have h2 : Δ < A.card := hs.2
            omega
        _ = K ^ (T + 1) := by rw [smul_eq_mul, pow_succ, mul_comm]
    · refine le_of_eq_of_le (sum_eq_zero fun u _ => sum_eq_zero fun f' _ => if_neg fun h => ?_)
        (Nat.zero_le _)
      exact hs (heavy_anti G (X_subset_step G s u) (heavy_runFrom_imp G Δ v T _ f' h))

open scoped Classical in
/-- **Aggregated bound.** If every member of `X'_f` is heavy after the peeling run on `f`, and `S` contains
all non-isolated vertices, then `Σ_f |X'_f| ≤ |S| · (|W| − (Δ+1))^T`. -/
theorem sum_card_le_of_heavy (Δ T : ℕ) (S : Finset W) (hS : ∀ v w, G.Adj v w → v ∈ S)
    (Xp : (Fin T → W) → Finset W) (hXp : ∀ f, ∀ e ∈ Xp f, Heavy G Δ e (run G T f)) :
    ∑ f : Fin T → W, (Xp f).card ≤ S.card * (Fintype.card W - (Δ + 1)) ^ T := by
  have hsub : ∀ f, Xp f ⊆ S.filter (fun e => Heavy G Δ e (run G T f)) := by
    intro f e he
    have hh := hXp f e he
    obtain ⟨w, hw⟩ := card_pos.1 (Nat.zero_lt_of_lt hh.2)
    exact mem_filter.2 ⟨hS e w (mem_filter.1 (mem_sdiff.1 hw).1).2, hh⟩
  calc ∑ f : Fin T → W, (Xp f).card
      ≤ ∑ f : Fin T → W, (S.filter (fun e => Heavy G Δ e (run G T f))).card :=
        sum_le_sum fun f _ => card_le_card (hsub f)
    _ = ∑ e ∈ S, ∑ f : Fin T → W, (if Heavy G Δ e (run G T f) then 1 else 0) := by
        simp only [card_filter]; exact sum_comm
    _ ≤ ∑ e ∈ S, (Fintype.card W - (Δ + 1)) ^ T := sum_le_sum fun e _ => heavy_count G Δ e T init
    _ = S.card * (Fintype.card W - (Δ + 1)) ^ T := by rw [sum_const, smul_eq_mul]

open scoped Classical in
/-- **Multiplicity version.** If `e ∈ X'_f` only when `e ∉ X` and `thr < L · deg_{G∖X}(e)` (each real
neighbour counted at most `L` times), then `Σ_f |X'_f| ≤ |S| · (|W| − (thr/L + 1))^T`. -/
theorem sum_card_le_of_mult (thr L T : ℕ) (hL : 0 < L) (S : Finset W) (hS : ∀ v w, G.Adj v w → v ∈ S)
    (Xp : (Fin T → W) → Finset W)
    (hXp : ∀ f, ∀ e ∈ Xp f, e ∉ (run G T f).X ∧ thr < L * (nbr G e \ (run G T f).X).card) :
    ∑ f : Fin T → W, (Xp f).card ≤ S.card * (Fintype.card W - (thr / L + 1)) ^ T := by
  refine sum_card_le_of_heavy G (thr / L) T S hS Xp fun f e he => ?_
  obtain ⟨h1, h2⟩ := hXp f e he
  exact ⟨h1, (Nat.div_lt_iff_lt_mul hL).2 (by rw [mul_comm]; exact h2)⟩

end MTSPPEEL

open scoped Classical in
theorem solution {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (Δ T : ℕ) (v : W) :
    (Finset.univ.filter (fun f : Fin T → W => v ∉ (MTSPPEEL.run G T f).X ∧
        Δ < (MTSPPEEL.nbr G v \ (MTSPPEEL.run G T f).X).card)).card ≤
      (Fintype.card W - (Δ + 1)) ^ T := by
  have h := MTSPPEEL.heavy_count G Δ v T MTSPPEEL.init
  rw [Finset.card_filter]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold MTSPPEEL.Heavy MTSPPEEL.run
  congr 1
