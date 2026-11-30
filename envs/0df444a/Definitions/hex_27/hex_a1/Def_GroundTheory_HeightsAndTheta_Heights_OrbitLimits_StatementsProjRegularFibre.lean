-- Prove2me | Definitions.hex_27.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularFibre
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularFibre
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:31:08.6228+00:00
-- url     : https://prove2.me/theorems/27a1c316-e920-478f-8e2c-5d6345bbf59f
-- title:
--   Statements Proj Regular Fibre
-- statement:
--   Definitions and structural lemmas for Statements Proj Regular Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsProjRegularFibre.lean

import Mathlib
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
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
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
def ProjRegularFibre.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (V : Set R.X) (BV : FinHolAtlas n V),
    HoloMap BV R.A Subtype.val → IsClosed V → (∀ x ∈ V, Ψ (segre (R.lift x x)) ≠ 0) →
    ∀ᵐ y, ((projCoord R Ψ ∘ Subtype.val : V → Fin n → ℂ) ⁻¹' {y} ∩ projRegular R Ψ BV).Finite
end GroundTheory.Heights₂.Heights.Targets


