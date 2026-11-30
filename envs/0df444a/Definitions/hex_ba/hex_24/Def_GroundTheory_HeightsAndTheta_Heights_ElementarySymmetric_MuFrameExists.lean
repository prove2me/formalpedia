-- Prove2me | Definitions.hex_ba.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameExists
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:27:24.558125+00:00
-- url     : https://prove2.me/theorems/ba24918a-1b0e-50ea-ac0f-2c63c1c37bfc
-- title:
--   Mu Frame Exists
-- statement:
--   Definitions and structural lemmas for Mu Frame Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/MuFrameExists.lean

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
def MuFrameExists.Statement (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) : Prop :=
  ∀ z ∈ mcPts (mCoordIdeal D.y), Nonempty (MuFrameAt H z)
end GroundTheory.Heights₂.Heights.NineStatements


