-- Prove2me | Definitions.hex_d1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthBoundFromCharactersPointDatumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthBoundFromCharactersPointDatumStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:27:05.382492+00:00
-- url     : https://prove2.me/theorems/d1631bec-3649-5464-9fd9-3673e7f9d3e1
-- title:
--   Depth Bound From Characters Point Datum Statement
-- statement:
--   Definitions and structural lemmas for Depth Bound From Characters Point Datum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthBoundFromCharactersPointDatumStatement.lean

import Mathlib
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthBoundFromCharactersPointDatum
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FB ev Dof)
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory


