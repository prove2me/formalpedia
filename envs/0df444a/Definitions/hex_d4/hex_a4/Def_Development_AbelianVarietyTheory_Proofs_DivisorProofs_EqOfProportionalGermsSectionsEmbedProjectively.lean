-- Prove2me | Definitions.hex_d4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProportionalGermsSectionsEmbedProjectively
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProportionalGermsSectionsEmbedProjectively
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:55:05.356972+00:00
-- url     : https://prove2.me/theorems/d4a41aa6-f9de-5e21-b671-d2b01204b3eb
-- title:
--   Eq Of Proportional Germs Sections Embed Projectively
-- statement:
--   Definitions and structural lemmas for Eq Of Proportional Germs Sections Embed Projectively, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfProportionalGermsSectionsEmbedProjectively.lean

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_50.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PullSec
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HomFixGerm
open GlobalTheory.AmpleSpan
end GlobalTheory.HomFixGerm


