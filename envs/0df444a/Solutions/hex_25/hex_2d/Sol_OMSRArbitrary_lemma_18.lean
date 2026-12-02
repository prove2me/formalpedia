-- Prove2me | solution 1 for OMSRArbitrary.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:24:34.774414+00:00
-- url     : https://prove2.me/submissions/7e72348e-2703-434e-966e-023bd558ace2

import Mathlib
import Definitions.hex_1b.hex_f5.Def_OMSRArbitrary_PerResource
import Definitions.hex_e4.hex_1c.Def_OMSRArbitrary_Releases
import Theorems.hex_6f.hex_c1.Thm_OMSRArbitrary_lemma_8

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds bestOf Outcome bit)
noncomputable section

namespace OMSRArbitrary.Dev.Core


variable {n m : ℕ}


theorem one_sub_g_pos (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Set.Icc 0 1)) (hg_one : g 1 < 1)
    (u : Seeds n) (hu : unitSeeds u) (k : Fin n) : 0 < 1 - g (u k) := by
  have := hg_mono (hu k) ⟨zero_le_one, le_rfl⟩ (hu k).2
  linarith

end OMSRArbitrary.Dev.Core
end
end

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds)
noncomputable section

namespace OMSRArbitrary

theorem chk_lemma_18 {n m : ℕ} (D : Instance n m) (hr : ∀ k, 0 < D.reward k)
    (hp : ∀ e ∈ D.edges, 0 < D.probability e)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_maps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1)) (hg_one : g 1 < 1)
    (c : ℝ → ℝ) (hc_int : IntegrableOn c (Set.Icc 0 1))
    (hc_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c x) (hc_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, c x ≤ g x)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρr : ∀ j k, ρ * D.reward j ≤ D.reward k)
    (u : Seeds n) (hu : unitSeeds u) (i : Fin n) (z : Seeds m) (t : Fin m)
    (hit : (i, t) ∈ D.edges) (hδ : 0 < deltaW D g u i z t) :
    demand D g c ρ u i z t ≤ g (u i) - c (u i) + c (u i) * wt D g ρ u i z t ∧
    ((∃ k, pgProbe D g u Finset.univ 0 (corrOutcome D z) t = some k ∧
        D.reward i * D.probability (i, t) * (1 - g (u i)) ≤ reducedPrice D g u k t) →
      deltaW D g u i z t ≤ boost D g u i z t ∧
        demand D g c ρ u i z t ≤
          (g (u i) - c (u i)) * sigmaW g ρ (u i) + c (u i) * wt D g ρ u i z t) ∧
    demand D g c ρ u i z t ≤
      (g (u i) - c (u i)) * vt D g ρ u i z t + c (u i) * wt D g ρ u i z t := by
  have hx : u i ∈ Set.Icc (0 : ℝ) 1 := hu i
  have hboost : 0 ≤ boost D g u i z t :=
    (OMSRArbitrary.lemma_8 D hr hp g hg_cont hg_mono hg_maps hg_one u hu i z).2.2 t hit
  have hc0 := hc_nonneg _ hx
  have hcg := hc_le _ hx
  have hg1 : 0 < 1 - g (u i) := Dev.Core.one_sub_g_pos g hg_mono hg_one u hu i
  have hσ0 : 0 ≤ sigma g (u i) := by unfold sigma; exact div_nonneg (by linarith) hg1.le
  have hσ1 : sigma g (u i) ≤ 1 := by
    unfold sigma
    rw [div_le_one hg1]
    have := hg_mono hx ⟨zero_le_one, le_rfl⟩ (hx.2)
    linarith
  have hρ0 := hρ.1
  have hρ1 := hρ.2
  have hs0 : 0 ≤ sigmaW g ρ (u i) := mul_nonneg hρ0 hσ0
  have hs1 : sigmaW g ρ (u i) ≤ 1 := by
    unfold sigmaW; nlinarith
  set π := piW D g u i z t with hπ
  have hδ' : 0 < 1 - g (u i) - π := hδ
  have hw0 : 0 ≤ wt D g ρ u i z t := by
    unfold wt wfun
    rw [← hπ]
    split_ifs with h
    · exact zero_le_one
    · have hlt : sigmaW g ρ (u i) < 1 := lt_of_le_of_ne hs1 h
      apply le_min zero_le_one
      apply div_nonneg hδ'.le
      exact mul_nonneg hg1.le (by linarith)
  have hπlt : π < 1 - g (u i) := by linarith
  have hgam : demand D g c ρ u i z t =
      max (min (g (u i) - c (u i) + c (u i) * wt D g ρ u i z t)
        (1 - g (u i) - π + (g (u i) - c (u i)) * sigmaW g ρ (u i) + c (u i) * wt D g ρ u i z t)
        - boost D g u i z t) 0 := by
    unfold demand gammaW beta1W beta2W
    rw [if_pos hπlt, if_pos hπlt]
    unfold wt
    rw [← hπ]
    congr 1
    ring
  have hA : demand D g c ρ u i z t ≤ g (u i) - c (u i) + c (u i) * wt D g ρ u i z t := by
    rw [hgam]
    apply max_le
    · have := min_le_left (g (u i) - c (u i) + c (u i) * wt D g ρ u i z t)
        (1 - g (u i) - π + (g (u i) - c (u i)) * sigmaW g ρ (u i) + c (u i) * wt D g ρ u i z t)
      linarith
    · have := mul_nonneg hc0 hw0
      linarith
  have hB : (∃ k, pgProbe D g u Finset.univ 0 (corrOutcome D z) t = some k ∧
        D.reward i * D.probability (i, t) * (1 - g (u i)) ≤ reducedPrice D g u k t) →
      deltaW D g u i z t ≤ boost D g u i z t ∧
        demand D g c ρ u i z t ≤
          (g (u i) - c (u i)) * sigmaW g ρ (u i) + c (u i) * wt D g ρ u i z t := by
    rintro ⟨k, hk, hge⟩
    have hrp : 0 < D.reward i * D.probability (i, t) := mul_pos (hr i) (hp _ hit)
    have hP : pgPrice D g u Finset.univ 0 (corrOutcome D z) t = reducedPrice D g u k t := by
      unfold pgPrice; rw [hk]
    have hbd : deltaW D g u i z t ≤ boost D g u i z t := by
      unfold deltaW boost
      rw [hP]
      have : 1 - g (u i) ≤ reducedPrice D g u k t / (D.reward i * D.probability (i, t)) := by
        rw [le_div_iff₀ hrp]; linarith
      have e : (reducedPrice D g u k t - pgPrice D g u (Finset.univ.erase i) 0 (corrOutcome D z) t) /
          (D.reward i * D.probability (i, t)) =
          reducedPrice D g u k t / (D.reward i * D.probability (i, t)) - π := by
        rw [sub_div]; rfl
      rw [e]; linarith
    refine ⟨hbd, ?_⟩
    rw [hgam]
    apply max_le
    · have := min_le_right (g (u i) - c (u i) + c (u i) * wt D g ρ u i z t)
        (1 - g (u i) - π + (g (u i) - c (u i)) * sigmaW g ρ (u i) + c (u i) * wt D g ρ u i z t)
      have hd : deltaW D g u i z t = 1 - g (u i) - π := rfl
      linarith
    · have := mul_nonneg (sub_nonneg.mpr hcg) hs0
      have := mul_nonneg hc0 hw0
      nlinarith
  refine ⟨hA, hB, ?_⟩
  unfold vt
  split_ifs with h
  · exact (hB h).2
  · simpa using hA

end OMSRArbitrary
end
end

theorem solution : type_of% @OMSRArbitrary.chk_lemma_18 := @OMSRArbitrary.chk_lemma_18
