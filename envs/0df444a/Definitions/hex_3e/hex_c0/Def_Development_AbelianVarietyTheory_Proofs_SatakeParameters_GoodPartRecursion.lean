-- Prove2me | Definitions.hex_3e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPartRecursion
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPartRecursion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:15.411925+00:00
-- url     : https://prove2.me/theorems/3ec07ba7-3c5b-5c7d-8531-66d9d438bd52
-- title:
--   Good Part Recursion
-- statement:
--   Definitions and structural lemmas for Good Part Recursion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GoodPartRecursion.lean

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentificationStatement
import Definitions.hex_41.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitComponentsDeterminedByPointOfBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Proof.GoodComponentRecursion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
end GlobalTheory.Proof.GoodComponentRecursion


