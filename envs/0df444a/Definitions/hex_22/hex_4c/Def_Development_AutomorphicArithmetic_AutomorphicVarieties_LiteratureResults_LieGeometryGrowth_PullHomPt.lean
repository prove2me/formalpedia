-- Prove2me | Definitions.hex_22.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullHomPt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullHomPt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:04:09.306122+00:00
-- url     : https://prove2.me/theorems/224c705e-44f7-5026-9816-58ee1daaab04
-- title:
--   Pull Hom Pt
-- statement:
--   Definitions and structural lemmas for Pull Hom Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PullHomPt.lean

import Definitions.hex_d9.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullPbD
import Definitions.hex_bd.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullProdDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
namespace UpperTheory.V.Lit.Geo
section
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
def tot (W : V → V) (z : V × ℝ) : V := flow W z.2 z.1
end
end UpperTheory.V.Lit.Geo


