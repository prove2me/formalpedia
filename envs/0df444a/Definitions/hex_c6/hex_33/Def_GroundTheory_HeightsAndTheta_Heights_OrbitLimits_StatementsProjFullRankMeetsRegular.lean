-- Prove2me | Definitions.hex_c6.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjFullRankMeetsRegular
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjFullRankMeetsRegular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T12:57:51.633921+00:00
-- url     : https://prove2.me/theorems/c633df17-159f-5786-8a8b-886d50293f4d
-- title:
--   Statements Proj Full Rank Meets Regular
-- statement:
--   Definitions and structural lemmas for Statements Proj Full Rank Meets Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsProjFullRankMeetsRegular.lean

import Mathlib
import Definitions.hex_46.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjFullRankDense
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
def ProjFullRankMeetsRegular.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (V : Set R.X) (BV : FinHolAtlas n V),
    HoloMap BV R.A Subtype.val → IsClosed V → (∀ x ∈ V, Ψ (segre (R.lift x x)) ≠ 0) →
    ∀ x ∈ projFullRank R BV, ∃ y ∈ connectedComponent x, y ∈ projRegular R Ψ BV
end GroundTheory.Heights₂.Heights.Targets


