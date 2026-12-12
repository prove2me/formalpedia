-- Prove2me | Definitions.hex_7e.hex_ec.Def_MTightCornerReduction
-- name    : MTightCornerReduction
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:31:20.657481+00:00
-- url     : https://prove2.me/theorems/7eece062-8f33-525e-a6b2-f7462c1e367e
-- title:
--   Matroid prophet module Submission.TightCorner.Reduction
-- statement:
--   Module `Submission.TightCorner.Reduction` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/Reduction.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_1a.hex_c2.Def_MOAIProbabilityMatroidProphetGluing
import Definitions.hex_2a.hex_45.Def_MOAIProbabilityMatroidProphetSeedLaw

/-! Parameterization of the trusted model and the lossless OpenAI simulation.
No fixed-vector guarantee at the record constant is assumed as an axiom. -/

namespace OAI.MatroidProphet
open MeasureTheory ProbabilityTheory

/-- The exact leaderboard output uses the prescribed number of independent fair seed bits. -/
def OneSampleAt.{u} (c : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (bits : ℕ) (ν : Measure (Seed bits)), bits = 53 * n + 27 ∧
      ν = bernoulliSeedLaw (fun _ : Fin bits => (1 / 2 : ℝ))
        (by intro; norm_num) (by intro; norm_num) ∧ IsProbabilityMeasure ν ∧
    ∃ (A : OnlineRule n bits), Feasible M A ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (S V : Ω → Weights n) (R : Ω → Seed bits),
        Measurable S → Measurable V → Measurable R →
        (∀ᵐ ω ∂μ, ∀ e, 0 ≤ S ω e) →
        (∀ᵐ ω ∂μ, ∀ e, 0 ≤ V ω e) →
        iIndepFun (pairedCoordinates S V) μ →
        (∀ e, Measure.map (fun ω => S ω e) μ = Measure.map (fun ω => V ω e) μ) →
        IndepFun (fun ω => (S ω, V ω)) R μ →
        Measure.map R μ = ν →
        Integrable (fun ω => optimum M (V ω)) μ →
        ∀ (π : Ω → ArrivalOrder n), Measurable π →
          Integrable (fun ω => reward A (R ω) (S ω) (V ω) (π ω)) μ ∧
          c * (∫ ω, optimum M (V ω) ∂μ) ≤
            ∫ ω, reward A (R ω) (S ω) (V ω) (π ω) ∂μ

/-- Comparator compatibility at the original coefficient, without fixing a seed law. -/
theorem oneSampleAtAnySeed_upstream.{u} :
    OneSampleAtAnySeed.{u} (((2 : ℝ) ^ 310)⁻¹) = OneSampleChallenge.{u} := rfl

/-- Forgetting the exact serialization constraints recovers the trusted general-seed interface. -/
theorem oneSampleAt_forget_seed_spec.{u} {c : ℝ} (h : OneSampleAt.{u} c) :
    OneSampleAtAnySeed.{u} c := by
  intro n M hM
  obtain ⟨bits, ν, _hbits, _hfair, hν, A, hA, hbound⟩ := h n M hM
  exact ⟨bits, ν, hν, A, hA, hbound⟩

/-- The universal fixed-vector inequality for the exact record seed. Its seed law is the
product law of independent fair bits (not an arbitrary probability measure), and the permutation
minimum is inside the seed expectation. -/
def FixedVectorAt (c : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ →
    ∃ (bits : ℕ) (ν : Measure (Seed bits)), bits = 53 * n + 27 ∧
      ν = bernoulliSeedLaw (fun _ : Fin bits => (1 / 2 : ℝ))
        (by intro; norm_num) (by intro; norm_num) ∧ IsProbabilityMeasure ν ∧
    ∃ (A : HiddenRule n bits),
      (∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        ∀ (r : Seed bits) (π : ArrivalOrder n) (t : ℕ),
          M.Indep (hiddenAcceptedThrough A r w π t : Set (Fin n))) ∧
      ∀ (w : Weights n), (∀ e, 0 ≤ w e) →
        c * optimum M w ≤ ∫ r, hiddenWorstReward A w r ∂ν

/-- The OpenAI reduction works unchanged at any coefficient. -/
theorem oneSampleAt_of_fixedVectorAt.{u} {c : ℝ} (hh : FixedVectorAt c) : OneSampleAt.{u} c := by
  intro n M hM
  obtain ⟨bits, ν, hbits, hνfair, hν, A, hA, hbound⟩ := hh n M hM
  letI := hν
  refine ⟨bits, ν, hbits, hνfair, hν, sampleSimulation A,
    sampleSimulation_feasible M A hA, ?_⟩
  intro Ω mΩ μ hμ S V R hS hV hR hSN hVN hi hlaw hseed hRlaw hopt π hπ
  exact oneSample_of_hidden M A ν c hA hbound μ S V R hS hV hR hSN hVN hi hlaw hseed hRlaw hopt π hπ

end OAI.MatroidProphet


