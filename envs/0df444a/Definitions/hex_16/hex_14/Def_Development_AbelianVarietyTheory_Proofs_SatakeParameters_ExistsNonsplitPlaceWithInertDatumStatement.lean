-- Prove2me | Definitions.hex_16.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatumStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T11:40:58.220322+00:00
-- url     : https://prove2.me/theorems/16144c28-92bd-56b7-be40-332db7ee63d6
-- title:
--   Exists Nonsplit Place With Inert Datum Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonsplit Place With Inert Datum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNonsplitPlaceWithInertDatumStatement.lean

import Mathlib
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatum
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


