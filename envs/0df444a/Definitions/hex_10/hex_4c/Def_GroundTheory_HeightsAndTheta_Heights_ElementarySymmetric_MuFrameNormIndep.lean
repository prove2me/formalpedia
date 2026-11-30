-- Prove2me | Definitions.hex_10.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:37.08439+00:00
-- url     : https://prove2.me/theorems/104c1cfe-f4ac-56a0-8400-6ccfabcb0065
-- title:
--   Mu Frame Norm Indep
-- statement:
--   Definitions and structural lemmas for Mu Frame Norm Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/MuFrameNormIndep.lean

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_42.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineMu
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
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
def MuFrameNormIndep.Statement (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) : Prop :=
  ∀ z ∈ D.Xo, ∀ d d' : MuFrameAt H z, d.norm = d'.norm
end GroundTheory.Heights₂.Heights.NineStatements


