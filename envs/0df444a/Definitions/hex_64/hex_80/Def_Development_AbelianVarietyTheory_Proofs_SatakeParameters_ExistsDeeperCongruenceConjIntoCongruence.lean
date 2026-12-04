-- Prove2me | Definitions.hex_64.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeeperCongruenceConjIntoCongruence
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeeperCongruenceConjIntoCongruence
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:24:22.880775+00:00
-- url     : https://prove2.me/theorems/6480d7b6-a1f2-5dab-9d1c-b1f5da4d0af4
-- title:
--   Exists Deeper Congruence Conj Into Congruence
-- statement:
--   Definitions and structural lemmas for Exists Deeper Congruence Conj Into Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDeeperCongruenceConjIntoCongruence.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_15.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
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
namespace GlobalTheory.ConjCong
end GlobalTheory.ConjCong


