-- Prove2me | Definitions.hex_ff.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUSemipositive
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUSemipositive
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:26:44.377553+00:00
-- url     : https://prove2.me/theorems/ff330e7f-25a3-5a00-b4aa-7ca8dd2d88e3
-- title:
--   St MUSemipositive
-- statement:
--   Definitions and structural lemmas for St MUSemipositive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StMUSemipositive.lean

import Mathlib
import Definitions.hex_1e.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HtBoundary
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
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
def MUSemipositive.Statement (D : FullerData II Ψ K ι Ω E Em) {M : XModel D.toComponentData}
    (S : BoundedRegularisationSetting M D.Xo D.mu.aMu (HtBoundary.cuspWt D)) : Prop :=
  ∀ B p q : ℕ, 4 * D.f + 2 ≤ B → 1 ≤ p → p ≤ q → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t' : ℝ, 0 < t' → t' ≤ t₀ →
    IsSemipositiveH (mCoordIdeal D.y) (MUc D.mu S B p q t')
end GroundTheory.Heights₂.Heights.NineStatements


