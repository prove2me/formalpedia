-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_le_half_subtour
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:32.367883+00:00
-- url     : https://prove2.me/submissions/0b937e4e-390f-42c6-981b-19b4741194ce

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MTSPHK
open Finset

variable {n : ℕ}

/-- The cut sum over unordered pairs as a double sum over ordered pairs. -/
lemma cut_sum (A : Finset (Fin n)) (x : Sym2 (Fin n) → ℝ) :
    ∑ e ∈ MetricTSPSublinear.cutEdges univ A, x e = ∑ u ∈ A, ∑ v ∈ Aᶜ, x s(u, v) := by
  classical
  unfold MetricTSPSublinear.cutEdges
  rw [Finset.sum_image]
  · rw [Finset.compl_eq_univ_sdiff, Finset.sum_product]
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hab hab'
    simp only at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · exfalso; rw [h1] at hab; exact hab'.2 hab.1

/-- Double sum over ordered pairs versus sum over unordered non-diagonal pairs. -/
lemma double_sum_sym2 (g : Sym2 (Fin n) → ℝ) (hg : ∀ a, g s(a, a) = 0) :
    ∑ u, ∑ v, g s(u, v) = 2 * ∑ e ∈ MetricTSPSublinear.pairsIn (univ : Finset (Fin n)), g e := by
  classical
  unfold MetricTSPSublinear.pairsIn
  rw [Finset.sum_sym2_filter_not_isDiag]
  rw [← Finset.sum_product']
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ ×ˢ univ : Finset (Fin n × Fin n))
    (fun p => p.1 < p.2) (fun p => g s(p.1, p.2))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2))
    (fun p => p.2 < p.1) (fun p => g s(p.1, p.2))
  have hdiag0 : ∑ p ∈ ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
      (fun p => ¬ p.2 < p.1), g s(p.1, p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter] at hp
    have : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1.2)
    rw [this, hg]
  have hswap : ∑ p ∈ ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 < p.2)).filter
      (fun p => p.2 < p.1), g s(p.1, p.2)
      = ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), g s(p.1, p.2) := by
    apply Finset.sum_nbij' Prod.swap Prod.swap
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨not_lt.mpr (le_of_lt hp), hp⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; simp [Sym2.eq_swap]
  have hoff : (univ : Finset (Fin n)).offDiag.filter (fun i => i.1 < i.2)
      = (univ ×ˢ univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  rw [hoff, ← hsplit, ← hsplit2, hdiag0, hswap]
  ring

end MTSPHK

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x →
      2 * cutLP d Finset.univ ≤ (1 / 2) * ∑ u, ∑ v, d u v * x u v) ∧
    ((∃ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x) →
      2 * cutLP d Finset.univ ≤ MetricTSP.hkValue d) := by
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => exact le_min (hdn u v) (hdn v u)
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hbdd : BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible Finset.univ x ∧
      t = ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * x e} := by
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  have key : ∀ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x →
      2 * cutLP d Finset.univ ≤ (1 / 2) * ∑ u, ∑ v, d u v * x u v := by
    intro x hx
    obtain ⟨hsym, hdiag, hnn, -, -, hcut⟩ := hx
    let y : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun u v => x u v / 2, fun u v => by simp only; rw [hsym]⟩
    have hy : ∀ u v, y s(u, v) = x u v / 2 := fun u v => rfl
    have hfeas : IsCutFeasible Finset.univ y := by
      refine ⟨fun e => ?_, fun A _ hAne hAU => ?_⟩
      · induction e with
        | _ u v => rw [hy]; exact div_nonneg (hnn u v) (by norm_num)
      · rw [MTSPHK.cut_sum]
        simp only [hy]
        have := hcut A hAne hAU
        have h2 : ∑ u ∈ A, ∑ v ∈ Aᶜ, x u v / 2 = (∑ u ∈ A, ∑ v ∈ Aᶜ, x u v) / 2 := by
          rw [Finset.sum_div]; congr 1; ext u; rw [Finset.sum_div]
        rw [h2]; linarith
    have hobj : ∑ e ∈ pairsIn Finset.univ, DoublingMST.edgeCost d e * y e =
        (1 / 4) * ∑ u, ∑ v, d u v * x u v := by
      have h := MTSPHK.double_sum_sym2 (fun e => DoublingMST.edgeCost d e * y e)
        (fun a => by rw [hcmk, (hd.1 a a).2 rfl, zero_mul])
      simp only [hcmk, hy] at h
      have h3 : ∑ u, ∑ v, d u v * (x u v / 2) = (1 / 2) * ∑ u, ∑ v, d u v * x u v := by
        rw [Finset.mul_sum]; congr 1; ext u; rw [Finset.mul_sum]; congr 1; ext v; ring
      linarith
    have := csInf_le hbdd ⟨y, hfeas, rfl⟩
    change cutLP d Finset.univ ≤ _ at this
    rw [hobj] at this
    linarith
  refine ⟨key, fun hne => ?_⟩
  obtain ⟨x0, hx0⟩ := hne
  have hset : ({t : ℝ | ∃ x : Fin n → Fin n → ℝ, MetricTSP.IsHeldKarp x ∧
      t = (1 / 2) * ∑ u, ∑ v, d u v * x u v}).Nonempty := ⟨_, x0, hx0, rfl⟩
  unfold MetricTSP.hkValue
  refine le_csInf hset ?_
  rintro t ⟨x, hx, rfl⟩
  exact key x hx
