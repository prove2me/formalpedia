-- Prove2me | Definitions.hex_66.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictionPointsAllX
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictionPointsAllX
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:16.542652+00:00
-- url     : https://prove2.me/theorems/66cab158-ca16-4fcd-ac85-875b03d31afa
-- title:
--   PRestriction Points All X
-- statement:
--   Definitions and structural lemmas for PRestriction Points All X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PRestrictionPointsAllX.lean

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts modVec resImage residue ResField)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


