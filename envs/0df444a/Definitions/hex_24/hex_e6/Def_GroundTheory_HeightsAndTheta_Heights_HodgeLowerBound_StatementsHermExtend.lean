-- Prove2me | Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:24.359046+00:00
-- url     : https://prove2.me/theorems/24e61eaa-5c74-569c-9aff-6cb2acbb3155
-- title:
--   Statements Herm Extend
-- statement:
--   Definitions and structural lemmas for Statements Herm Extend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHermExtend.lean

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
def SmoothAlong {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) (f : V → ℝ) : Prop :=
  ∀ z ∈ S, ∃ U ∈ 𝓝 z, ∃ G : V → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U ∧ ∀ w ∈ U ∩ S, f w = G w
def HermExtend.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (a : K → ℤ)
    (F : ((Σ k, ι k) → ℂ) → ℝ), IsMultiHomogIdeal P → (∀ z ∈ mcPts P, 0 < F z) →
    (∀ z ∈ mcPts P, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → F (torusSmul c z) = (∏ k, ‖c k‖ ^ a k) * F z) →
    SmoothAlong (mcPts P) F →
    ∃ Z : HermLine ι, Z.a = a ∧ IsSmoothHerm Z ∧ ∀ z ∈ mcPts P, Z.h z = F z
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


