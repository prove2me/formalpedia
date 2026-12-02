-- Prove2me | solution 1 for SFLOracleLowerBound.Hardness.concave_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T01:02:11.752198+00:00
-- url     : https://prove2.me/submissions/2feeccef-8fae-40a2-a838-6ad5d1587171

import Mathlib
import Definitions.hex_51.hex_af.Def_SFLOracleLowerBound_Hardness_SetFunctions

set_option autoImplicit false

noncomputable section

open SFLOracleLowerBound SFLOracleLowerBound.Hardness
open Classical Finset MeasureTheory
open scoped ENNReal

/-- Exactness (modularity) of `A ↦ #(A ∩ W)`: union and intersection with `W`
    satisfy inclusion-exclusion exactly. -/
theorem inter_card_ideal {E : Type} [Fintype E] [DecidableEq E]
    (W S T : Finset E) :
    ((S ∪ T) ∩ W).card + ((S ∩ T) ∩ W).card = (S ∩ W).card + (T ∩ W).card := by
  have h : (S ∪ T) ∩ W = (S ∩ W) ∪ (T ∩ W) := by ext x; aesop
  have h' : (S ∩ T) ∩ W = (S ∩ W) ∩ (T ∩ W) := by ext x; aesop
  rw [h, h', Finset.card_union_add_card_inter]

namespace P2MHole01_692bda1e
/-- Weight on `x` when interpolating between the endpoints `x` and `y + t`. -/
noncomputable def wa (x y t : ℝ) : ℝ := t / (y - x + t)

/-- Weight on `y + t` when interpolating between the endpoints `x` and `y + t`. -/
noncomputable def wb (x y t : ℝ) : ℝ := (y - x) / (y - x + t)

lemma wa_nonneg (x y t : ℝ) (hxy : x ≤ y) (ht : 0 ≤ t) : 0 ≤ wa x y t := by
  unfold wa
  exact div_nonneg ht (by linarith)

lemma wb_nonneg (x y t : ℝ) (hxy : x ≤ y) (ht : 0 ≤ t) : 0 ≤ wb x y t := by
  unfold wb
  exact div_nonneg (by linarith) (by linarith)

lemma wa_wb_sum1 (x y t : ℝ) (h : y - x + t ≠ 0) : wa x y t + wb x y t = 1 := by
  unfold wa
  unfold wb
  field_simp [h]
  ring

/-- `y` is the convex combination of `x` and `y + t` with weights `wa`, `wb`. -/
lemma y_as_conv (x y t : ℝ) (h : y - x + t ≠ 0) : y = wa x y t * x + wb x y t * (y + t) := by
  have hfA : t / (y - x + t) * x + (y - x) / (y - x + t) * (y + t) =
      (t * x + (y - x) * (y + t)) / (y - x + t) := by
    ring
  have hfB : (t * x + (y - x) * (y + t)) / (y - x + t) = y := by
    rw [div_eq_iff h]
    ring
  calc
    y = (t * x + (y - x) * (y + t)) / (y - x + t) := hfB.symm
    _ = t / (y - x + t) * x + (y - x) / (y - x + t) * (y + t) := by rw [hfA]
    _ = wa x y t * x + wb x y t * (y + t) := by rfl

/-- `x + t` is the convex combination of `x` and `y + t` with weights `wb`, `wa`. -/
lemma xtp_as_conv (x y t : ℝ) (h : y - x + t ≠ 0) : x + t = wb x y t * x + wa x y t * (y + t) := by
  have hfA : (y - x) / (y - x + t) * x + t / (y - x + t) * (y + t) =
      ((y - x) * x + t * (y + t)) / (y - x + t) := by
    ring
  have hfB : ((y - x) * x + t * (y + t)) / (y - x + t) = x + t := by
    rw [div_eq_iff h]
    ring
  calc
    x + t = ((y - x) * x + t * (y + t)) / (y - x + t) := hfB.symm
    _ = (y - x) / (y - x + t) * x + t / (y - x + t) * (y + t) := by rw [hfA]
    _ = wb x y t * x + wa x y t * (y + t) := by rfl

/-- Bridge between `•` and `*` on ℝ. -/
lemma smul_star_bridge (a b u v : ℝ) : a • u + b • v = a * u + b * v := by
  simp [smul_eq_mul]

theorem solution (g : ℝ → ℝ) (hg : ConcaveOn ℝ Set.univ g) (x y t : ℝ) (hxy : x ≤ y) (ht : (0 : ℝ) ≤ t) :
  g (x + t) + g y ≥ g (y + t) + g x := by
  by_cases hd0 : y - x = 0
  · have h : y = x := by linarith
    subst y
    exact le_rfl
  have hd : 0 ≤ y - x := by linarith
  have hdt' : y - x + t ≠ 0 := by
    intro h0
    have hyx : y - x = 0 := by linarith [h0]
    exact hd0 hyx
  let a1 := wa x y t
  let b1 := wb x y t
  have ha : 0 ≤ a1 := wa_nonneg x y t hxy ht
  have hb : 0 ≤ b1 := wb_nonneg x y t hxy ht
  have hab : a1 + b1 = 1 := wa_wb_sum1 x y t hdt'
  have h1 : y = a1 * x + b1 * (y + t) := y_as_conv x y t hdt'
  have h2 : x + t = b1 * x + a1 * (y + t) := xtp_as_conv x y t hdt'
  have hA : a1 • g x + b1 • g (y + t) ≤ g y := by
    have h : a1 • g x + b1 • g (y + t) ≤ g (a1 • x + b1 • (y + t)) :=
      @hg.2 x (by simp) (y + t) (by simp) a1 b1 ha hb hab
    calc
      a1 • g x + b1 • g (y + t) ≤ g (a1 • x + b1 • (y + t)) := h
      _ = g (a1 * x + b1 * (y + t)) := by rw [smul_star_bridge a1 b1 x (y + t)]
      _ = g y := by rw [← h1]
  have hB : b1 • g x + a1 • g (y + t) ≤ g (x + t) := by
    have h : b1 • g x + a1 • g (y + t) ≤ g (b1 • x + a1 • (y + t)) :=
      @hg.2 x (by simp) (y + t) (by simp) b1 a1 hb ha (by linarith [hab])
    calc
      b1 • g x + a1 • g (y + t) ≤ g (b1 • x + a1 • (y + t)) := h
      _ = g (b1 * x + a1 * (y + t)) := by rw [smul_star_bridge b1 a1 x (y + t)]
      _ = g (x + t) := by rw [← h2]
  calc
    g (x + t) + g y ≥ (b1 • g x + a1 • g (y + t)) + (a1 • g x + b1 • g (y + t)) :=
      add_le_add hB hA
    _ = (b1 + a1) • g x + (a1 + b1) • g (y + t) := by ring
    _ = (1 : ℝ) • g x + (1 : ℝ) • g (y + t) := by rw [hab, add_comm b1 a1, hab]
    _ = g x + g (y + t) := by ring
    _ = g (y + t) + g x := by ring
end P2MHole01_692bda1e

/-- Diminishing returns: for concave `g`, adding the same `t ≥ 0` to the smaller
    of `x ≤ y` gains at least as much as adding it to the larger. -/
-- riskiest
theorem concave_diminish (g : ℝ → ℝ) (hg : ConcaveOn ℝ Set.univ g)
    (x y t : ℝ) (hxy : x ≤ y) (ht : 0 ≤ t) :
    g (x + t) + g y ≥ g (y + t) + g x := by
  (first | exact P2MHole01_692bda1e.solution g hg x y t hxy ht | (apply P2MHole01_692bda1e.solution <;> assumption))

/-- Monotonicity transfers through `A ↦ #(A ∩ W)`. -/
theorem monotone_combine {E : Type} [Fintype E] [DecidableEq E]
    (W : Finset E) (g : ℝ → ℝ) (hm : Monotone g)
    (A B : Finset E) (hAB : A ⊆ B) :
    g (A ∩ W).card ≤ g (B ∩ W).card := by
  have hA : A ∩ W ⊆ B := le_trans Finset.inter_subset_left hAB
  have hW : A ∩ W ⊆ W := Finset.inter_subset_right
  exact hm (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_inter hA hW)))

/-- Lemma 3, p.6. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E]
    (W : Finset E) (g : ℝ → ℝ) (hg : ConcaveOn ℝ Set.univ g) :
    NonmonotoneSubmod.Shared.Submodular (fun A : Finset E => g (A ∩ W).card) ∧
    (Monotone g → SetMonotone (fun A : Finset E => g (A ∩ W).card)) := by
  refine ⟨?_, ?_⟩
  · exact fun S T => by
      -- a := #(S∩W), b := #(T∩W), c := #((S∪T)∩W), d := #((S∩T)∩W)
      have hdAsub : (S ∩ T) ∩ W ⊆ S ∩ W := Finset.subset_inter
          (le_trans Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_right
      have hdBsub : (S ∩ T) ∩ W ⊆ T ∩ W := Finset.subset_inter
          (le_trans Finset.inter_subset_left Finset.inter_subset_right) Finset.inter_subset_right
      have hdA : ((S ∩ T) ∩ W).card ≤ (S ∩ W).card := Finset.card_le_card hdAsub
      have hdB : ((S ∩ T) ∩ W).card ≤ (T ∩ W).card := Finset.card_le_card hdBsub
      have hchord := concave_diminish g hg ((S ∩ T) ∩ W).card (T ∩ W).card
          (((S ∩ W).card : ℝ) - ((S ∩ T) ∩ W).card)
          (Nat.cast_le.mpr hdB) (sub_nonneg.mpr (Nat.cast_le.mpr hdA))
      have eqA : ((S ∩ T) ∩ W).card + (((S ∩ W).card : ℝ) - ((S ∩ T) ∩ W).card) =
          (S ∩ W).card := by ring
      have idnr : ((S ∩ W).card : ℝ) + (T ∩ W).card =
          ((S ∪ T) ∩ W).card + ((S ∩ T) ∩ W).card := by
        rw [←Nat.cast_add, ←Nat.cast_add, inter_card_ideal W S T]
      have eqC : (T ∩ W).card + (((S ∩ W).card : ℝ) - ((S ∩ T) ∩ W).card) =
          ((S ∪ T) ∩ W).card := by linarith [idnr]
      rw [eqA, eqC] at hchord
      exact hchord
  · exact fun mg A B hAB => monotone_combine W g mg A B hAB
