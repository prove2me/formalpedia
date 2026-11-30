-- Prove2me | Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:00:23.571733+00:00
-- url     : https://prove2.me/theorems/474c3e2c-d3e7-5f00-8f4f-d255768e7d27
-- title:
--   ULog Bound
-- statement:
--   Definitions and structural lemmas for ULog Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
namespace FullerData
variable (D : FullerData II Ψ K ι Ω E Em)
def hodgeNormSq (z : (Σ k, ι k) → ℂ) (v : Fin D.N → Em) : ℝ :=
  ∑ τ, 2 * ‖D.herm.emb τ D.herm.ξ‖ *
    ∑ a, ‖((D.per z τ)⁻¹ *ᵥ fun b => D.herm.emb τ (v b)) a‖ ^ 2
def lam1 (z : (Σ k, ι k) → ℂ) : ℝ :=
  sInf {x : ℝ | ∃ v ∈ D.herm.L, v ≠ 0 ∧ x = Real.sqrt (D.hodgeNormSq z v)}
end FullerData
def rootDiscr (Em : Type) [Field Em] [NumberField Em] : ℝ :=
  |(discr Em : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ Em : ℝ))
def LamOneChart.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ a, ∃ C > (0 : ℝ), ∀ t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ, ‖t‖ ≤ 1 / 2 →
    (D.chart a).γ t ∈ D.Xo → (D.lam1 ((D.chart a).γ t))⁻¹ ^ 2 ≤ C * (D.chart a).logR t
def ULamOne.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ z ∈ D.Xo, D.cuspU z ≤ ((Fintype.card Ψ * (D.N - D.j) : ℕ) : ℝ) *
    (2 * Real.posLog (D.lam1 z)⁻¹ +
      Real.log (2 * ((Fintype.card Ψ * (D.N - D.j) : ℕ) : ℝ) * rootDiscr Em))
def PhiHomLog.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ A0 : HermLine ι, A0.a = D.mu.aMu → IsSmoothHerm A0 →
    ∀ a, ∃ C > (0 : ℝ), ∀ t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ, ‖t‖ ≤ 1 / 2 →
      (D.chart a).γ t ∈ D.Xo →
        |phMu D.mu ((D.chart a).γ t) - Real.log (A0.h ((D.chart a).γ t))| ≤
          C * Real.log ((D.chart a).logR t)
def ULogBound.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ A0 : HermLine ι, A0.a = D.mu.aMu → IsSmoothHerm A0 →
    ∀ a, ∃ C > (0 : ℝ), ∀ t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ, ‖t‖ ≤ 1 / 2 →
      (D.chart a).γ t ∈ D.Xo →
        D.cuspU ((D.chart a).γ t) ≤ C * Real.log ((D.chart a).logR t) ∧
        |phMu D.mu ((D.chart a).γ t) + D.cuspU ((D.chart a).γ t) - Real.log (A0.h ((D.chart a).γ t))| ≤
          C * Real.log ((D.chart a).logR t)
end GroundTheory.Heights₂.Heights.NineStatements


