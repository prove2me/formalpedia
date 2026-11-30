-- Prove2me | Definitions.hex_b0.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ObjectsTied
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ObjectsTied
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:12:40.94899+00:00
-- url     : https://prove2.me/theorems/b037f329-254d-4445-a86a-80614da21170
-- title:
--   Objects Tied
-- statement:
--   Definitions and structural lemmas for Objects Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ObjectsTied.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
def GenLeadMinor0NeZero.Statement : Prop :=
  ∀ (F : Type) [Field F] (Ψ : Type) (n j : ℕ) (τ : Ψ) (a : Fin (n - 1)), leadMinor (genMat0Fr F Ψ n j τ) a ≠ 0
end GroundTheory.Heights₂.Heights.LowerBoundFree


