-- Prove2me | Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:01.26742+00:00
-- url     : https://prove2.me/theorems/114a4e90-06ee-5f9f-b459-52716edea232
-- title:
--   Conjugation On Units
-- statement:
--   Definitions and structural lemmas for Conjugation On Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
section Mat
variable {ι : Type} [Fintype ι] {a : ℕ}
def mulI (M N : LieI ι a) : LieI ι a := Matrix.of.symm (Matrix.of M * Matrix.of N)
def conjL (A B : LieI ι a) : LieI ι a →L[ℝ] LieI ι a :=
  LinearMap.toContinuousLinearMap
    ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (Matrix.of A) ∘ₗ
      LinearMap.mulRight ℝ (Matrix.of B) ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)
end Mat
section Orb
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))
open Classical in

def opI (M : LieI ι a) : X →L[ℂ] X := if h : IsUnit (Matrix.of M) then ρ h.unit else 0
end Orb
section Rapid
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
def Good (𝒢 : Submodule ℂ (V → X)) (G : V → X) : Prop :=
  Continuous G ∧ (∀ N : ℕ, ∃ C : ℝ, ∀ y, (1 + ‖y‖) ^ N * ‖G y‖ ≤ C) ∧
    ∃ D : LieI ι a → V → X, (∀ Z, D Z ∈ 𝒢) ∧
      ∀ y, ∃ D' : LieI ι a →L[ℝ] X, (∀ Z, D' Z = D Z y) ∧ HasFDerivAt (orb ρ (G y)) D' (oneI ι a)
variable {ρ} {𝒢 : Submodule ℂ (V → X)}
end Rapid
section Smooth
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
end Smooth
section FT
variable {V P X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] (β : V →L[ℝ] V →L[ℝ] ℝ)
end FT
section Gen
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure] (β : V →L[ℝ] V →L[ℝ] ℝ)
end Gen
end ConjugationOnUnits
end PositivityTheory.jumpWindows
end


