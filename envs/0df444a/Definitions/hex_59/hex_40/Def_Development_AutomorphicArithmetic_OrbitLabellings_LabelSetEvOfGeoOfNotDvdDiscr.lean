-- Prove2me | Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetEvOfGeoOfNotDvdDiscr
-- name    : Development_AutomorphicArithmetic_OrbitLabellings_LabelSetEvOfGeoOfNotDvdDiscr
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:01:59.50756+00:00
-- url     : https://prove2.me/theorems/5940696b-6a89-53e7-817e-afccd20f37e6
-- title:
--   Label Set Ev Of Geo Of Not Dvd Discr
-- statement:
--   Definitions and structural lemmas for Label Set Ev Of Geo Of Not Dvd Discr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/LabelSetEvOfGeoOfNotDvdDiscr.lean

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_3d.hex_f7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrFin
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestBis
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF UpperTheory.G2 NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ


