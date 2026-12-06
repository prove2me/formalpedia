-- Prove2me | solution 1 for SponsoredAssort.prior_independent
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:05:12.605235+00:00
-- url     : https://prove2.me/submissions/2598d816-8d64-4625-9c8f-9ebee6f92ae3

import Mathlib
import Definitions.hex_a4.hex_1e.Def_SponsoredAssort_gammaPI

open scoped NNReal ENNReal
open MeasureTheory

namespace SponsoredAssort

lemma pi_firstBest_zero {n : ℕ} (r : Fin n → ℝ) : firstBest r (0 : Attr n) = 0 := by
  have hw : ∀ S : Finset (Fin n), welfare r S (0 : Attr n) = 0 := by
    intro S
    unfold welfare
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [choiceProb]
  unfold firstBest
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun S _ => (hw S).le
  · exact (hw ∅).symm.le.trans (Finset.le_sup' (fun S => welfare r S 0) (Finset.mem_univ _))

lemma pi_firstBest_pos {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (v : Attr n) (hv : v ≠ 0) :
    0 < firstBest r v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hden : 0 < 1 + ∑ j ∈ (Finset.univ : Finset (Fin n)), (v j : ℝ) := by
    have : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), (v j : ℝ) :=
      Finset.sum_nonneg fun j _ => (v j).2
    linarith
  have hpos : 0 < welfare r Finset.univ v := by
    unfold welfare
    apply Finset.sum_pos'
    · intro i _
      simp only [choiceProb, Finset.mem_univ, if_true]
      exact mul_nonneg (hr i).le (div_nonneg (v i).2 hden.le)
    · refine ⟨k, Finset.mem_univ _, ?_⟩
      simp only [choiceProb, Finset.mem_univ, if_true]
      have : (0 : ℝ) < v k := by
        have := (v k).2
        exact lt_of_le_of_ne this (fun h => hk (by ext; simpa using h.symm))
      exact mul_pos (hr k) (div_pos this hden)
  exact hpos.trans_le (Finset.le_sup' (fun S => welfare r S v) (Finset.mem_univ _))

lemma pi_firstBest_le {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (v : Attr n) :
    firstBest r v ≤ ∑ i, r i := by
  unfold firstBest
  refine Finset.sup'_le _ _ fun S _ => ?_
  unfold welfare
  calc ∑ i ∈ S, r i * choiceProb S v i ≤ ∑ i ∈ S, r i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 : choiceProb S v i ≤ 1 := by
          simp only [choiceProb, hi, if_true]
          have hs : (v i : ℝ) ≤ ∑ j ∈ S, (v j : ℝ) :=
            Finset.single_le_sum (f := fun j => (v j : ℝ)) (fun j _ => (v j).2) hi
          rw [div_le_one (by have := (v i).2; linarith)]
          linarith
        nlinarith [hr i]
    _ ≤ ∑ i, r i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => (hr i).le

lemma pi_clause1 {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (m : Mechanism n) :
    worstCaseRatio r m =
      ⨅ (v : Attr n) (_ : v ≠ 0),
        ENNReal.ofReal (welfare r (m.alloc v) v) / ENNReal.ofReal (firstBest r v) := by
  set c := ⨅ (v : Attr n) (_ : v ≠ 0),
        ENNReal.ofReal (welfare r (m.alloc v) v) / ENNReal.ofReal (firstBest r v) with hc
  apply le_antisymm
  · refine le_iInf₂ fun v hv => ?_
    have hfb := pi_firstBest_pos r hr v hv
    unfold worstCaseRatio
    refine (iInf_le _ (Measure.dirac v)).trans ?_
    have hne : expFirstBest r (Measure.dirac v) ≠ 0 := by
      simp [expFirstBest, lintegral_dirac, hfb]
    refine (iInf_le _ (inferInstance : IsProbabilityMeasure (Measure.dirac v))).trans ((iInf_le _ hne).trans ?_)
    simp [expWelfare, expFirstBest, lintegral_dirac]
  · unfold worstCaseRatio
    refine le_iInf fun F => le_iInf fun hF => le_iInf fun hne => ?_
    have hpt : ∀ v : Attr n, c * ENNReal.ofReal (firstBest r v) ≤
        ENNReal.ofReal (welfare r (m.alloc v) v) := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp [pi_firstBest_zero]
      · have hfb := pi_firstBest_pos r hr v hv
        have h1 : c ≤ ENNReal.ofReal (welfare r (m.alloc v) v) /
            ENNReal.ofReal (firstBest r v) := iInf₂_le v hv
        calc c * ENNReal.ofReal (firstBest r v)
            ≤ ENNReal.ofReal (welfare r (m.alloc v) v) / ENNReal.ofReal (firstBest r v) *
              ENNReal.ofReal (firstBest r v) := by gcongr
          _ = ENNReal.ofReal (welfare r (m.alloc v) v) :=
              ENNReal.div_mul_cancel (by simpa using hfb) ENNReal.ofReal_ne_top
    have htop : expFirstBest r F ≠ ⊤ := by
      unfold expFirstBest
      refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (∑ i, r i) ∂F) ?_ ?_
      · simp [lintegral_const, measure_univ]
      · exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (pi_firstBest_le r hr v)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl htop)]
    unfold expFirstBest expWelfare
    exact (lintegral_const_mul_le c _).trans (lintegral_mono hpt)

end SponsoredAssort

theorem solution {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    (∀ m : SponsoredAssort.Mechanism n, SponsoredAssort.worstCaseRatio r m =
      ⨅ (v : SponsoredAssort.Attr n) (_ : v ≠ 0),
        ENNReal.ofReal (SponsoredAssort.welfare r (m.alloc v) v) /
          ENNReal.ofReal (SponsoredAssort.firstBest r v)) ∧
    SponsoredAssort.gammaPI r = ⨆ (m : SponsoredAssort.Mechanism n)
      (_ : SponsoredAssort.IsIC r m) (_ : SponsoredAssort.IsIR r m),
      ⨅ (v : SponsoredAssort.Attr n) (_ : v ≠ 0),
        ENNReal.ofReal (SponsoredAssort.welfare r (m.alloc v) v) /
          ENNReal.ofReal (SponsoredAssort.firstBest r v) := by
  refine ⟨fun m => SponsoredAssort.pi_clause1 r hr m, ?_⟩
  unfold SponsoredAssort.gammaPI
  simp only [SponsoredAssort.pi_clause1 r hr]
