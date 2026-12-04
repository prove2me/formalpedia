-- Prove2me | Definitions.hex_b7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDoubleCosetCommutingMapPrincipalCongruenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDoubleCosetCommutingMapPrincipalCongruenceStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:53.527568+00:00
-- url     : https://prove2.me/theorems/b76e7197-2105-5725-ad56-5e604fa2c8b9
-- title:
--   Exists Double Coset Commuting Map Principal Congruence Statement
-- statement:
--   Definitions and structural lemmas for Exists Double Coset Commuting Map Principal Congruence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDoubleCosetCommutingMapPrincipalCongruenceStatement.lean

import Mathlib
import Definitions.hex_97.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDoubleCosetCommutingMapPrincipalCongruence
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_78.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeDEqSum
import Definitions.hex_64.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeeperCongruenceConjIntoCongruence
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


