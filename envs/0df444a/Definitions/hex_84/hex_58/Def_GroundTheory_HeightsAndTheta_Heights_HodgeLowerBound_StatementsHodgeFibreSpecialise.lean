-- Prove2me | Definitions.hex_84.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSpecialise
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSpecialise
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:46:37.617441+00:00
-- url     : https://prove2.me/theorems/84582082-3127-571d-882b-9ef2c42b9152
-- title:
--   Statements Hodge Fibre Specialise
-- statement:
--   Definitions and structural lemmas for Statements Hodge Fibre Specialise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFibreSpecialise.lean

import Mathlib
import Definitions.hex_9e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelPointSteps
import Definitions.hex_19.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibrePtNeZero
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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
def HodgeFibreSpecialise.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (P : PlueckerData D) (τ : Ψ)
    (b : Fin D.N → E τ) (z : (Σ k, ι k) → ℂ) (wF : Fin (P.M τ (jIdx D)) → ℂ)
    (wW : Fin (P.M τ (lastIdx D)) → ℂ),
    IsHodgeFrame D τ b → z ∈ mcPts (mCoordIdeal D.y) → IsHodgeFibrePt P τ z wF wW →
    (∃ (lam : Ω) (mu : ℂ), lam ≠ 0 ∧ mu ≠ 0 ∧ ∀ m, ∃ (s : Ω) (v : ℂ),
      P.gen τ (jIdx D) m (b ∘ Fin.castLE (jIdx D).isLt) = lam * s ∧ IsValueAt D.y s z v ∧
        wF m = mu * v) ∧
    (∃ (lam : Ω) (mu : ℂ), lam ≠ 0 ∧ mu ≠ 0 ∧ ∀ m, ∃ (s : Ω) (v : ℂ),
      P.gen τ (lastIdx D) m (b ∘ Fin.castLE (lastIdx D).isLt) = lam * s ∧ IsValueAt D.y s z v ∧
        wW m = mu * v)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


