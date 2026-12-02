-- Prove2me | solution 1 for BetheKS.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:14:16.94513+00:00
-- url     : https://prove2.me/submissions/980c1f4b-ba3e-4da5-81ff-2c656fef33d2

import Mathlib
import Definitions.hex_52.hex_e6.Def_BetheKS_cavityIter

section
set_option autoImplicit false

namespace BetheKS.Dev.L32

variable {V : Type} [DecidableEq V]

lemma den_ge (G : SimpleGraph V) [G.LocallyFinite] (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ)
    (u v : V) (huv : G.Adj u v) (f : V → ℝ)
    (hf : ∀ w ∈ (G.neighborFinset u).erase v, 0 ≤ f w ∧ f w ≤ cDelta t δ) :
    t ^ 2 + δ ≤ t ^ 2 + (G.degree u : ℝ) - 1 + δ - t * ∑ w ∈ (G.neighborFinset u).erase v, f w := by
  have hv : v ∈ G.neighborFinset u := by simpa using huv
  have hcard : (((G.neighborFinset u).erase v).card : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree]
    have : 1 ≤ G.degree u := by
      have := Finset.card_pos.mpr ⟨v, hv⟩
      exact this
    push_cast [Nat.cast_sub this]; ring
  have hs : ∑ w ∈ (G.neighborFinset u).erase v, f w ≤
      (((G.neighborFinset u).erase v).card : ℝ) * cDelta t δ := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun w hw => (hf w hw).2)
  have hpos : 0 < t ^ 2 + δ := by positivity
  have htc : t * cDelta t δ = t ^ 2 / (t ^ 2 + δ) := by
    unfold cDelta; field_simp
  have h1 : t * cDelta t δ ≤ 1 := by
    rw [htc, div_le_one hpos]; linarith
  have hcard0 : (0:ℝ) ≤ (G.degree u : ℝ) - 1 := by rw [← hcard]; positivity
  have : t * ∑ w ∈ (G.neighborFinset u).erase v, f w ≤ ((G.degree u : ℝ) - 1) := by
    calc t * ∑ w ∈ (G.neighborFinset u).erase v, f w
        ≤ t * ((((G.neighborFinset u).erase v).card : ℝ) * cDelta t δ) :=
          mul_le_mul_of_nonneg_left hs ht.le
      _ = (((G.neighborFinset u).erase v).card : ℝ) * (t * cDelta t δ) := by ring
      _ ≤ (((G.neighborFinset u).erase v).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [mul_one, hcard]
  linarith

lemma bounds (G : SimpleGraph V) [G.LocallyFinite] (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) :
    ∀ M u v, G.Adj u v → 0 ≤ cavIter G t δ M u v ∧ cavIter G t δ M u v ≤ cDelta t δ := by
  intro M
  induction M with
  | zero =>
    intro u v _
    simp only [cavIter]
    exact ⟨le_refl _, by unfold cDelta; positivity⟩
  | succ M ih =>
    intro u v huv
    have hD := den_ge G t δ ht hδ u v huv (fun w => cavIter G t δ M w u) (by
      intro w hw
      have : G.Adj w u := by
        have h2 : w ∈ G.neighborFinset u := (Finset.mem_erase.mp hw).2
        exact ((SimpleGraph.mem_neighborFinset _ _ _).mp h2).symm
      exact ih w u this)
    have hpos : 0 < t ^ 2 + δ := by positivity
    simp only [cavIter]
    refine ⟨div_nonneg ht.le (by linarith), ?_⟩
    unfold cDelta
    exact div_le_div_of_nonneg_left ht.le hpos hD

theorem main (d t δ : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (hδ : 0 < δ)
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (huv : G.Adj u v) :
    cavIter G t δ 0 u v = 0 ∧ Monotone (fun M => cavIter G t δ M u v) ∧
      ∀ M, cavIter G t δ M u v ≤ cDelta t δ := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) ht
  have hb := bounds G t δ ht0 hδ
  have hpos : 0 < t ^ 2 + δ := by positivity
  refine ⟨rfl, ?_, fun M => (hb M u v huv).2⟩
  have step : ∀ M u v, G.Adj u v → cavIter G t δ M u v ≤ cavIter G t δ (M + 1) u v := by
    intro M
    induction M with
    | zero => intro u v huv; simpa [cavIter] using (hb 1 u v huv).1
    | succ M ih =>
      intro u v huv
      have hadj : ∀ w ∈ (G.neighborFinset u).erase v, G.Adj w u := by
        intro w hw
        have h2 : w ∈ G.neighborFinset u := (Finset.mem_erase.mp hw).2
        exact ((SimpleGraph.mem_neighborFinset _ _ _).mp h2).symm
      have hD := den_ge G t δ ht0 hδ u v huv (fun w => cavIter G t δ M w u) (fun w hw => hb M w u (hadj w hw))
      have hsum : ∑ w ∈ (G.neighborFinset u).erase v, cavIter G t δ M w u ≤
          ∑ w ∈ (G.neighborFinset u).erase v, cavIter G t δ (M + 1) w u :=
        Finset.sum_le_sum (fun w hw => ih w u (hadj w hw))
      show t / _ ≤ t / _
      have hD' := den_ge G t δ ht0 hδ u v huv (fun w => cavIter G t δ (M + 1) w u)
        (fun w hw => hb (M + 1) w u (hadj w hw))
      apply div_le_div_of_nonneg_left ht0.le (lt_of_lt_of_le hpos hD')
      have := mul_le_mul_of_nonneg_left hsum ht0.le
      linarith
  exact monotone_nat_of_le_succ (fun M => step M u v huv)

end BetheKS.Dev.L32
end

section
set_option autoImplicit false

namespace BetheKS

theorem chk_lemma_3_2 (d t δ : ℝ) (hd : 1 < d) (ht : Real.sqrt d ≤ t) (hδ : 0 < δ)
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (u v : V) (huv : G.Adj u v) :
    cavIter G t δ 0 u v = 0 ∧ Monotone (fun M => cavIter G t δ M u v) ∧
      ∀ M, cavIter G t δ M u v ≤ cDelta t δ :=
  BetheKS.Dev.L32.main d t δ hd ht hδ G u v huv

end BetheKS
end

theorem solution : type_of% @BetheKS.chk_lemma_3_2 := @BetheKS.chk_lemma_3_2
