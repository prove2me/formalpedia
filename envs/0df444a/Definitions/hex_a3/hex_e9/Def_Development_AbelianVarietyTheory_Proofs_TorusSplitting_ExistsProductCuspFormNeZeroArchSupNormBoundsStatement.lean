-- Prove2me | Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsProductCuspFormNeZeroArchSupNormBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsProductCuspFormNeZeroArchSupNormBoundsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T04:50:10.067681+00:00
-- url     : https://prove2.me/theorems/a3e9608b-7f69-5407-b8ac-b377ca0ce4be
-- title:
--   Exists Product Cusp Form Ne Zero Arch Sup Norm Bounds Statement
-- statement:
--   Definitions and structural lemmas for Exists Product Cusp Form Ne Zero Arch Sup Norm Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsProductCuspFormNeZeroArchSupNormBoundsStatement.lean

import Mathlib
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsProductCuspFormNeZeroArchSupNormBounds
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory


