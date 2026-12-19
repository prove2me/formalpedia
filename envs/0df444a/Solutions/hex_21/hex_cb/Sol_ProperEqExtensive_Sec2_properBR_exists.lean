-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properBR_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:11:24.452027+00:00
-- url     : https://prove2.me/submissions/11ddfee7-e765-4b60-8479-463a884b86cc

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem devUtil_update_self {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type}
    [∀ i, Fintype (S i)] (G : NFGame ι S) (i : ι) (π : ∀ j, S j → ℝ) (p : S i → ℝ) (a : S i) :
    G.devUtil i a (Function.update π i p) = G.devUtil i a π := by
  unfold NFGame.devUtil
  congr 1
  convert Function.update_idem p (pureMixed a) π using 2

theorem properBR_exists' {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (i : ι) [Nonempty (S i)] (π : ∀ j, S j → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : S i → ℝ, G.IsEpsProperBR ε i (Function.update π i p) := by
  classical
  set f : S i → ℝ := fun a => G.devUtil i a π
  set lev : S i → ℕ := fun a =>
    ((Finset.univ.image f).filter (fun v => f a < v)).card
  have hlev : ∀ a b, f a < f b → lev b < lev a := by
    intro a b hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨f b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨b, rfl⟩, hlt⟩
      · simp
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, lt_trans hlt hv.2⟩
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  set w0 : S i → ℝ := fun a => δ ^ lev a
  have hw0 : ∀ a, 0 < w0 a := fun a => pow_pos hδ0 _
  set Z := ∑ a, w0 a
  have hZ : 0 < Z := Finset.sum_pos (fun a _ => hw0 a) Finset.univ_nonempty
  refine ⟨fun a => w0 a / Z, ⟨fun a => ?_, ?_⟩, fun a b hlt => ?_⟩
  · simp only [Function.update_self]; exact div_pos (hw0 a) hZ
  · simp only [Function.update_self]; rw [← Finset.sum_div, div_self hZ.ne']
  · rw [devUtil_update_self, devUtil_update_self] at hlt
    simp only [Function.update_self]
    have hl := hlev a b hlt
    have key : w0 a ≤ δ * w0 b := by
      show δ ^ lev a ≤ δ * δ ^ lev b
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hδ0.le hδ1 hl
    have key2 : w0 a ≤ ε * w0 b := key.trans (mul_le_mul_of_nonneg_right hδε (hw0 b).le)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right key2 hZ.le

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (i : ι) [Nonempty (S i)] (π : ∀ j, S j → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : S i → ℝ, G.IsEpsProperBR ε i (Function.update π i p) :=
  ProperEqExtensive.Sec2.properBR_exists' G i π ε hε
