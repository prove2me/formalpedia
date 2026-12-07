-- Prove2me | solution 1 for AcycTesting.NearLinear.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:53:32.49974+00:00
-- url     : https://prove2.me/submissions/d5b94dee-b75b-4ed1-ac92-8ef58d5caaf0

import Mathlib
import Definitions.hex_cc.hex_5c.Def_AcycTesting_NearLinear_PermCores
import Definitions.hex_64.hex_01.Def_AcycTesting_NearLinear_Forests

set_option autoImplicit false

namespace AcycTesting.NearLinear

open Finset

/-- Shift by `k` in the layer coordinate. -/
def shiftBy {X : Type*} (W : ℕ) (k : ZMod W) : ZMod W × X → ZMod W × X := fun y => (y.1 + k, y.2)

lemma shiftBy_preserves {U X : Type*} (ρ : CoreMaps X) (W : ℕ) (F : ColGraph U) (k : ZMod W)
    (f : U → ZMod W × X) (hf : PreservesEdges (coverMaps ρ W) F f) :
    PreservesEdges (coverMaps ρ W) F (shiftBy W k ∘ f) := by
  intro e he
  have h := hf e he
  simp only [Function.comp, shiftBy, coverMaps] at h ⊢
  rw [h]
  ext <;> simp; ring

lemma shiftBy_inj {X : Type*} (W : ℕ) (k : ZMod W) : Function.Injective (shiftBy (X := X) W k) := by
  intro a b h
  simp only [shiftBy, Prod.mk.injEq] at h
  exact Prod.ext (add_right_cancel h.1) h.2

lemma shiftBy_cancel {X : Type*} (W : ℕ) (k : ZMod W) (y : ZMod W × X) :
    shiftBy W (-k) (shiftBy W k y) = y := by
  simp [shiftBy]

lemma shiftBy_cancel' {X : Type*} (W : ℕ) (k : ZMod W) (y : ZMod W × X) :
    shiftBy W k (shiftBy W (-k) y) = y := by
  simp [shiftBy]

theorem lemma_5_4' {U X : Type*} [Fintype U] [Fintype X] (ρ : CoreMaps X) (hρ : IsPermCore ρ)
    (W : ℕ) [NeZero W] (F : ColGraph U) (hF : IsColForest F) :
    (1 - (Fintype.card U : ℝ) / (W : ℝ)) * (Emb (coverMaps ρ W) F : ℝ) ≤
      (EmbAvoid ρ W F : ℝ) := by
  classical
  let S : Finset (U → ZMod W × X) :=
    univ.filter (fun f => Function.Injective f ∧ PreservesEdges (coverMaps ρ W) F f)
  let good : (U → ZMod W × X) → ZMod W → Prop := fun f k => ∀ u, (f u).1 + k ≠ 0
  have hE : Emb (coverMaps ρ W) F = S.card := by
    unfold Emb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hA : EmbAvoid ρ W F = (S.filter (fun f => good f 0)).card := by
    unfold EmbAvoid
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
    congr 1
    apply filter_congr
    intro f _
    simp [good, and_assoc]
  -- each shift gives the same count
  have hk : ∀ k : ZMod W, (S.filter (fun f => good f k)).card = (S.filter (fun f => good f 0)).card := by
    intro k
    apply card_nbij' (fun f => shiftBy W k ∘ f) (fun f => shiftBy W (-k) ∘ f)
    · intro f hf
      simp only [S, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, good] at hf ⊢
      refine ⟨⟨(shiftBy_inj W k).comp hf.1.1, shiftBy_preserves ρ W F k f hf.1.2⟩, ?_⟩
      intro u; simpa [shiftBy] using hf.2 u
    · intro f hf
      simp only [S, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, good] at hf ⊢
      refine ⟨⟨(shiftBy_inj W (-k)).comp hf.1.1, shiftBy_preserves ρ W F (-k) f hf.1.2⟩, ?_⟩
      intro u; simpa [shiftBy] using hf.2 u
    · intro f _; funext u; simp [shiftBy_cancel]
    · intro f _; funext u; simp [shiftBy_cancel']
  -- each f is good for at least W - |U| shifts
  have hgood : ∀ f : U → ZMod W × X,
      W ≤ (univ.filter (fun k => good f k)).card + Fintype.card U := by
    intro f
    have hbad : (univ.filter (fun k => ¬ good f k)).card ≤ Fintype.card U := by
      calc (univ.filter (fun k => ¬ good f k)).card
          ≤ (univ.image (fun u => -(f u).1)).card := by
            apply card_le_card
            intro k hk
            simp only [good, mem_filter, mem_univ, true_and, not_forall, not_not] at hk
            obtain ⟨u, hu⟩ := hk
            simp only [mem_image, mem_univ, true_and]
            exact ⟨u, by rw [neg_eq_iff_add_eq_zero]; exact hu⟩
        _ ≤ (univ : Finset U).card := card_image_le
        _ = Fintype.card U := card_univ
    have := card_filter_add_card_filter_not (s := (univ : Finset (ZMod W)))
      (fun k => good f k)
    rw [card_univ, ZMod.card] at this
    omega
  -- double count
  have hdc : W * (S.filter (fun f => good f 0)).card + Fintype.card U * S.card ≥ W * S.card := by
    have h1 : ∑ k : ZMod W, (S.filter (fun f => good f k)).card
        = W * (S.filter (fun f => good f 0)).card := by
      rw [sum_congr rfl (fun k _ => hk k), sum_const, card_univ, ZMod.card, smul_eq_mul]
    have h2 : ∑ k : ZMod W, (S.filter (fun f => good f k)).card
        = ∑ f ∈ S, (univ.filter (fun k => good f k)).card := by
      simp only [card_filter]
      exact sum_comm
    have h3 : ∑ f ∈ S, W ≤ ∑ f ∈ S, ((univ.filter (fun k => good f k)).card + Fintype.card U) :=
      sum_le_sum (fun f _ => hgood f)
    rw [sum_add_distrib, ← h2, h1, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h3
    linarith
  rw [hE, hA]
  have hW : (0 : ℝ) < W := by
    have : (0 : ℕ) < W := Nat.pos_of_ne_zero (NeZero.ne W)
    exact_mod_cast this
  have hdcR : (W : ℝ) * S.card ≤ W * (S.filter (fun f => good f 0)).card + Fintype.card U * S.card := by
    exact_mod_cast hdc
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_div_iff₀ hW]
  nlinarith

end AcycTesting.NearLinear

open AcycTesting.NearLinear in
theorem solution {U X : Type*} [Fintype U] [Fintype X] (ρ : CoreMaps X) (hρ : IsPermCore ρ)
    (W : ℕ) [NeZero W] (F : ColGraph U) (hF : IsColForest F) :
    (1 - (Fintype.card U : ℝ) / (W : ℝ)) * (Emb (coverMaps ρ W) F : ℝ) ≤
      (EmbAvoid ρ W F : ℝ) :=
  lemma_5_4' ρ hρ W F hF

#print axioms solution
