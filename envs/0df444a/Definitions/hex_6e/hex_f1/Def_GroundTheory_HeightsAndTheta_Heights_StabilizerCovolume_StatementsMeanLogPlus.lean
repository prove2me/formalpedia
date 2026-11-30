-- Prove2me | Definitions.hex_6e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:25:59.466687+00:00
-- url     : https://prove2.me/theorems/6ef171fb-0d3c-5a55-8b1e-a568ba66a5a9
-- title:
--   Statements Mean Log Plus
-- statement:
--   Definitions and structural lemmas for Statements Mean Log Plus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StatementsMeanLogPlus.lean

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree MeasureTheory
open scoped Matrix
def HasSpanningBound (Em : Type) [Field Em] [NumberField Em] (vr : ℝ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → 𝓞 Em), Submodule.span ℚ (Set.range fun i => (a i : Em)) = ⊤ ∧
    ∀ (σ : Em →+* ℂ) (i : Fin m), ‖σ (a i)‖ ≤ vr
namespace FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
def isoCount (t : ℝ) (z : (Σ k, ι k) → ℂ) : ℝ :=
  ({v | v ∈ D.herm.L ∧ v ≠ 0 ∧ hermForm Em D.herm.H v v = 0 ∧ D.hodgeNormSq z v < t ^ 2}.ncard : ℝ)
def meanX (g : ((Σ k, ι k) → ℂ) → ℝ) : ℝ :=
  ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ => phMu D.mu) g / degMu D.mu
abbrev XoPts : Type := {z : (Σ k, ι k) → ℂ // z ∈ D.Xo}
end FullerData
def IsTorusInv {K : Type} {ι : K → Type} (g : ((Σ k, ι k) → ℂ) → ℝ) : Prop :=
  ∀ z, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → g (torusSmul c z) = g z
section Statements
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
def MeanLogPlus.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  3 * D.j' + 1 ≤ D.N → ∀ vr : ℝ, HasSpanningBound Em vr →
    D.meanX (fun z => max 0 (Real.log (vr ^ (-(1 / 2 : ℝ)) / D.lam1 z))) ≤ 3
def InvariantMean.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∃ ν : Measure D.XoPts, IsProbabilityMeasure ν ∧
    (∀ t : ℝ, 0 < t → Integrable (fun z : D.XoPts => D.isoCount t z) ν) ∧
    ∀ g : ((Σ k, ι k) → ℂ) → ℝ, IsTorusInv g → Integrable (fun z : D.XoPts => g z) ν →
      D.meanX g = ∫ z, g z ∂ν
def FirstMinPos.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ z ∈ D.Xo, 0 < D.lam1 z
def CountMeasurable.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  Measurable (fun z : D.XoPts => D.lam1 z) ∧ ∀ t : ℝ, Measurable (fun z : D.XoPts => D.isoCount t z)
def ShortVectors.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ vr : ℝ, HasSpanningBound Em vr → ∀ t : ℝ, 0 < t → t ≤ vr ^ (-(1 / 2 : ℝ)) → ∀ z ∈ D.Xo, D.lam1 z < t →
    1 ≤ D.isoCount t z ∧ D.isoCount t z ≤ (3 * t / D.lam1 z) ^ (2 * D.f * D.j')
def CountScaling.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ θ t : ℝ, 0 < θ → 0 < t →
    D.meanX (D.isoCount (θ * t)) = θ ^ ((2 * D.f * (D.N - 1) : ℕ) : ℝ) * D.meanX (D.isoCount t)
end Statements
namespace Gauss
end Gauss
end GroundTheory.Heights₂.Heights.NineStatements


