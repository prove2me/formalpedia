-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec7_reservoir
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:31:47.56982+00:00
-- url     : https://prove2.me/submissions/3156f5d3-bddf-4cc6-89c1-46b54f1cefae

import Theorems.hex_e7.hex_54.Thm_IdentityTesting39_ExactRadius_res_witness
import Theorems.hex_bd.hex_dc.Thm_IdentityTesting39_ExactRadius_res_lift

open MeasureTheory
open scoped BigOperators
open IdentityTesting39.ExactRadius

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (ε n j : ℝ) (x : MomentFamily ι)
    (hq : ProbabilityVector q) (hε : StrictRadius q ε)
    (hdiff : ∀ i, q i < 1/8) (hsmall : ε ≤ 1/256) (hn : 2 ≤ n)
    (hx : x ∈ feasibleMoments q ε .all) (hcost : objective q .all n x ≤ j) :
    ∃ R : Finset ι,
      1/4 ≤ ∑ i ∈ R, q i ∧ (∑ i ∈ R, q i) < 3/8 ∧
      ProbabilityVector (collapsedReference q R) ∧
      Largest (collapsedReference q R) none ∧
      5/8 ≤ 1-collapsedReference q R none ∧
      (∃ y ∈ feasibleMoments (collapsedReference q R) ε (.deficit none),
        objective (collapsedReference q R) (.deficit none) n y ≤ 256*j) ∧
      programValue (collapsedReference q R) ε n (.deficit none) ≤ 256*j ∧
      Measurable (liftVector q R) ∧
      (∀ P : CollapsedLabels R → ℝ, ProbabilityVector P →
        ProbabilityVector (liftVector q R P) ∧
        FoundationsRL.GeneralDM.totalVariationDiscrete (liftVector q R P) q = FoundationsRL.GeneralDM.totalVariationDiscrete P (collapsedReference q R)) ∧
      (∀ π : Measure (CollapsedLabels R → ℝ), NormalizedPrior π →
        NormalizedPrior (liftPrior q R π) ∧
        MarkovChainCLT.tvDist (poissonMixture n (liftPrior q R π)) (poissonExperiment n q) ≤
          MarkovChainCLT.tvDist (poissonMixture n π) (poissonExperiment n (collapsedReference q R))) := by
  have hn0 : (0:ℝ) ≤ n := by linarith
  obtain ⟨R, hR1, hR2, y, hy, hyc⟩ := res_witness q ε n j x hq hε.1 hdiff hsmall hn0 hx hcost
  obtain ⟨hmeas, hP, hπ⟩ := res_lift q R n hq (by linarith) hn0
  have hqnn : ∀ i, 0 ≤ q i := fun i => hq.1 i
  have hsumc : ∑ i : {i // i ∉ R}, q i.val = ∑ i ∈ Rᶜ, q i :=
    (Finset.sum_subtype (Rᶜ) (fun i => by simp) (fun i => q i)).symm
  have hprob : ProbabilityVector (collapsedReference q R) := by
    refine ⟨fun a => ?_, ?_⟩
    · cases a with
      | none => exact Finset.sum_nonneg (fun i _ => hqnn i)
      | some i => exact hqnn i.val
    · rw [Fintype.sum_option]
      simp only [collapsedReference]
      rw [hsumc, Finset.sum_add_sum_compl]
      exact hq.2
  refine ⟨R, hR1, hR2, hprob, ?_, ?_, ⟨y, hy, hyc⟩, ?_, hmeas, hP, hπ⟩
  · intro a
    cases a with
    | none => exact le_rfl
    | some i =>
      simp only [collapsedReference]
      linarith [hdiff i.val]
  · simp only [collapsedReference]; linarith
  · refine le_trans (csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩) hyc
    rintro v ⟨z, hz, rfl⟩
    refine le_trans ?_ (le_max_left _ _)
    apply mul_nonneg hn0
    apply Finset.sum_nonneg
    intro a _
    unfold triangularCost
    apply div_nonneg (sq_nonneg _)
    have := hz.2.1 a
    have := hprob.1 a
    linarith
