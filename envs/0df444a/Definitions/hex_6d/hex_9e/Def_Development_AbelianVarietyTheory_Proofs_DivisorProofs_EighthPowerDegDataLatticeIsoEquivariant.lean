-- Prove2me | Definitions.hex_6d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:00:42.915272+00:00
-- url     : https://prove2.me/theorems/6d9e94ed-e1f9-5d0b-894c-5c15c95d3ce5
-- title:
--   Eighth Power Deg Data Lattice Iso Equivariant
-- statement:
--   Definitions and structural lemmas for Eighth Power Deg Data Lattice Iso Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerDegDataLatticeIsoEquivariant.lean

import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_b2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersEightfoldProductEqEighthPowerStatement
import Definitions.hex_24.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEndomorphismClosedFibreTorusCharacStatement
import Definitions.hex_c0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMapOfIntegralMatrixActionStatement
import Definitions.hex_9b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataEighthPowerViaCharacterMapsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8


