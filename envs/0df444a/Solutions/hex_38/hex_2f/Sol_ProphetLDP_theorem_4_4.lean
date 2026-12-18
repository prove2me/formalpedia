-- Prove2me | solution 1 for ProphetLDP.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:20.822655+00:00
-- url     : https://prove2.me/submissions/43097234-b21a-467f-83e5-5e138e3685ca

import Theorems.hex_bf.hex_23.Thm_ProphetLDP_firstTrue_isStoppingRule
import Theorems.hex_c9.hex_b9.Thm_ProphetLDP_firstTrue_reward
import Theorems.hex_c4.hex_75.Thm_ProphetLDP_proposition_4_1
import Theorems.hex_80.hex_9f.Thm_ProphetLDP_proposition_4_3

open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal

private lemma phi_bound (ε : ℝ) (x w : ℝ≥0∞) : phi ε x w ≤ x+w := by
  have he := Real.exp_pos ε
  have h (a : ℝ) (ha : a ≤ 1 + Real.exp ε) :
      ENNReal.ofReal (a/(1+Real.exp ε)) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal ((div_le_one (by linarith : 0 < 1 + Real.exp ε)).2 ha)
  calc
    phi ε x w ≤ 1 * max x w + 1 * min x w :=
      add_le_add (mul_le_mul_left (h (Real.exp ε) (by linarith)) _) (mul_le_mul_left (h 1 (by linarith)) _)
    _ = x+w := by rcases le_total x w with h|h <;> simp [h, add_comm]

private lemma recursion {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) (j : ℕ) :
    Wseq ε F j ≠ ∞ ∧ calW ε F j = Wseq ε F j := by
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    let w := Wseq ε F (j+1)
    obtain ⟨hw, hcal⟩ := recursion ε hε F hF (j+1)
    haveI : IsProbabilityMeasure (F i) := (hF i).1
    have hb : (∫⁻ x, phi ε x w ∂F i) ≤ mean (F i) + w := by
      calc
        _ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)+w ∂F i := lintegral_mono fun x => phi_bound ε x w
        _ = _ := by simp [lintegral_add_left measurable_coe_nnreal_ennreal, mean]
    have hp := proposition_4_3 ε hε (F i) (hF i) w.toNNReal
    rw [ENNReal.coe_toNNReal hw] at hp
    rw [Wseq, calW, dif_pos hj, dif_pos hj, hcal]
    exact ⟨(max_lt (max_lt (hF i).2.lt_top hw.lt_top) (hb.trans_lt (ENNReal.add_lt_top.mpr ⟨(hF i).2.lt_top,hw.lt_top⟩))).ne,
      hp.2.1.trans hp.2.2⟩
  · simp [Wseq, calW, hj]
termination_by n-j

theorem solution (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    let Qs : Fin n → Kernel ℝ≥0 Bool := fun i => R ε (F i) (Wseq ε F (i.val + 1))
    let τs : (Fin n → ℝ≥0 × Bool) → WithTop (Fin n) := firstTrue (fun i ω => (ω i).2)
    (∀ i, IsLDP ε (Qs i)) ∧
      IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Bool) => (ω i).2) τs ∧
      stopValue F Qs τs = W ε F ∧ W ε F = Wseq ε F 0 := by
  have h := (proposition_4_1 ε hε F hF).trans (recursion ε hε F hF 0).2
  refine ⟨?_, firstTrue_isStoppingRule _, (firstTrue_reward ε hε F hF).trans h.symm, h⟩
  intro i
  have hp := (proposition_4_3 ε hε (F i) (hF i) (Wseq ε F (i.val+1)).toNNReal).1
  rwa [ENNReal.coe_toNNReal (recursion ε hε F hF _).1] at hp
