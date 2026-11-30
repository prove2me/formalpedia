-- Prove2me | Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:53:20.749746+00:00
-- url     : https://prove2.me/theorems/de91c40d-7dfa-57da-abb3-44e4cb200261
-- title:
--   Exists Torus Of Period Hermitian Statement
-- statement:
--   Definitions and structural lemmas for Exists Torus Of Period Hermitian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsTorusOfPeriodHermitianStatement.lean

import Mathlib
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitian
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


