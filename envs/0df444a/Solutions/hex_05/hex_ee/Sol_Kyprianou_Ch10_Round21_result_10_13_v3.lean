-- Prove2me | solution 1 for Kyprianou.Ch10.Round21.result_10_13_v3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T04:41:48.308139+00:00
-- url     : https://prove2.me/submissions/a81f91f0-0a11-4422-9d86-1ffec376a7ee

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
import Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.Round9
open Kyprianou.Ch10.LampertiRepair

/-- Lemma 10.13, re-pointed onto the time-indexed family and onto the native
habitat of the CBI law.

Two changes to the source type are forced, and both are recorded.

First, the conditioning interface.  The source type asks a single measure
`Conditioning.CandidateLaw` to be the size-biased density tilt at every time,
and the single-measure form is refuted by
`Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts`.  The repair
indexes the conditioned law by time: the family
`Kyprianou.Ch10.Round21.ConditionedLawFamily` carries one measure per time,
the tilted mass is one at every time, and the immigration law is read off the
family at the conditioning time.

Second, the habitat of the CBI law.  The source type asks for
`B : Immigration.CBIRaw Ω` with `B.state = Y.process` and
`B.original x = C.tilted`.  The clause `Immigration.CBIRaw.starts_at`
demands `B.original y {omega | state 0 omega = y} = 1` for *every* y, so with
`state = Y.process` the sample space must realise every initial mass; on the
canonical CSBP sample space `Y.process 0` is constantly x, so the set is
empty for every other y and no such B exists.  The law is therefore moved to
its native habitat `Time → Mass`, where the state is the projection and the
initial mass is a free coordinate, and the identification with the conditioned
population law is carried by the path-measure equality, exactly as the Proved
donor `Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet`
carries it.  The identification is the source clause `B.original x = C.tilted`
read on paths.

The hypothesis bundle is the bundle of the source type and of that donor, and
is not strengthened: the donor's clause `Mechanism.HasCumulantODE u T` is
absorbed by `HasIdentifiedMechanism Y T`, which already carries the same
witness, and the cumulant is carried by `u` in the CBI Laplace functional.
The content of the leaf is unchanged: the immigration mechanism is the
size-biased one, its Laplace exponent is the derivative of the branching
mechanism minus the right slope, and the CBI Laplace functional holds. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (I : Immigration.Parameters)
          (B : Immigration.CBIRaw (Time → Mass))
          (u : Time → Time → Time),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          B.state = (fun t p => p t) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I u ∧
          (∀ y t : Time, 0 < y →
            (B.original y).map (fun p => fun s : Iic t => p s) =
              ((Y.law y).withDensity (populationDensity Y ρ y t)).map
                (fun w => fun s : Iic t => Y.process s.1 w)) := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T ρ hB hM hCd hY hk hρ hn x hx
  obtain ⟨I, B, u₀, hODE, hState, hDrift, hJumps, hPhi, hGap, hLap, hPath⟩ :=
    canonical_lemma_10_13_with_immigration_triplet Ω m Y T ρ hB hM hCd hY hk hρ hn
  obtain ⟨hmono, hle, hcoord⟩ := population_natural_past Y
  let C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω :=
    { original := Y.law x
      tilted := fun t => (Y.law x).withDensity (populationDensity Y ρ x t)
      original_probability := Y.probability x
      filtration := naturalPast Y
      filtration_increases := hmono }
  have hC (t : Time) : C.tilted t = (Y.law x).withDensity (populationDensity Y ρ x t) := by
    rfl
  refine ⟨C, I, B, fun t θ => Real.toNNReal (u₀ (t : ℝ) θ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Kyprianou.Ch10.Round21.IsPopulationConditioningFamily
    refine ⟨rfl, fun t => rfl, ?_⟩
    intro t A ht hA
    rw [hC t]
    exact withDensity_apply (populationDensity Y ρ x t) (hle t A hA)
  · intro t
    have hfm := actual_population_first_moment Y T hY hk ρ hρ hn x t hx
    have hs : Integrable (fun ω : Ω =>
        Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) (Y.law x) :=
      hfm.1.const_mul _
    have hdiv : Integrable (fun ω : Ω =>
        (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) / (x : ℝ)) (Y.law x) := by
      have h2 : (fun ω : Ω =>
          (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) / (x : ℝ)) =
          (fun ω : Ω =>
            (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) * ((x : ℝ)⁻¹)) := by
        funext ω
        exact div_eq_mul_inv _ _
      rw [h2]
      exact hs.mul_const ((x : ℝ)⁻¹)
    have hExp : (∫ ω, Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal ∂ Y.law x) = (x : ℝ) := by
      rw [integral_const_mul, hfm.2]
      have he : Real.exp (ρ * (t : ℝ)) * Real.exp (-ρ * (t : ℝ)) = 1 := by
        rw [← Real.exp_add]
        have hz : ρ * (t : ℝ) + -ρ * (t : ℝ) = 0 := by ring
        rw [hz, Real.exp_zero]
      calc
        Real.exp (ρ * (t : ℝ)) * ((x : ℝ) * Real.exp (-ρ * (t : ℝ)))
            = (Real.exp (ρ * (t : ℝ)) * Real.exp (-ρ * (t : ℝ))) * (x : ℝ) := by ring
        _ = (x : ℝ) := by rw [he]; ring
    rw [hC t, withDensity_apply (populationDensity Y ρ x t) MeasurableSet.univ]
    rw [setLIntegral_univ]
    exact population_density_integrates_to_one Y ρ x t hx hdiv hExp
  · exact hState
  · exact hPhi
  · exact hGap
  · exact hLap
  · exact hPath
