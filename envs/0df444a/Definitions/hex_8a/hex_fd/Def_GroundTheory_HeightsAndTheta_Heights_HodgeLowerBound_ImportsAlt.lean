-- Prove2me | Definitions.hex_8a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ImportsAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ImportsAlt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:08:41.267976+00:00
-- url     : https://prove2.me/theorems/8afd02f0-ab33-504a-a01e-833fb8358963
-- title:
--   Imports Alt
-- statement:
--   Definitions and structural lemmas for Imports Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ImportsAlt.lean

import Mathlib
import Definitions.hex_11.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices_InstFintypeFlIdx
import Definitions.hex_99.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagComplexPointsOverX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
def HodgeFlagSign.Statement : Prop :=
  ∀ (II : IntersectionSystem), IsIntersectionSystem II →
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (F : RootPoly Ψ N),
      IndefiniteRowSideFullHecke.LowerBoundFree.Nine.hFl II F = (-1) ^ (dimFl Ψ N + 1) * hFl Ψ N II F
end GroundTheory.Heights₂.Heights.LowerBoundFree


