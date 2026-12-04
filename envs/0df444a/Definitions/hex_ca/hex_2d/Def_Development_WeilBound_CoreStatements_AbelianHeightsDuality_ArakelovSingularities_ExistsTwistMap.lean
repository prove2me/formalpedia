-- Prove2me | Definitions.hex_ca.hex_2d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExistsTwistMap
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ExistsTwistMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:13:26.627171+00:00
-- url     : https://prove2.me/theorems/ca2da06e-8e3e-590a-a215-92dcab854bfd
-- title:
--   Exists Twist Map
-- statement:
--   Definitions and structural lemmas for Exists Twist Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/ExistsTwistMap.lean

import Mathlib
import Definitions.hex_db.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfLeChart
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace LBIso IsProjOver)
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace
namespace GlobalTheory.Amb
end GlobalTheory.Amb


