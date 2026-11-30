-- Prove2me | Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:13.150651+00:00
-- url     : https://prove2.me/theorems/2561b60b-ea5e-5371-a75f-a1fb7f00e79d
-- title:
--   PMu Frame Exists
-- statement:
--   Definitions and structural lemmas for PMu Frame Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuFrameExists.lean

import Mathlib
import Definitions.hex_ba.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameExists
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
end GroundTheory.Heights₂.Heights.NineStatements


