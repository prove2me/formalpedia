-- Prove2me | Definitions.hex_76.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPointHeightFS
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPointHeightFS
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:56:18.1777+00:00
-- url     : https://prove2.me/theorems/7688f5ef-ea34-4f10-8478-bd52f46d1bb1
-- title:
--   Statements Point Height FS
-- statement:
--   Definitions and structural lemmas for Statements Point Height FS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPointHeightFS.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
noncomputable section
def PointHeightFS.Statement : Prop :=
  ∀ I : AllFam, I.IsFamily → hhOf I 0 = 0
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


