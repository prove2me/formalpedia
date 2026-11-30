-- Prove2me | Definitions.hex_bb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameGeneratorResidual
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameGeneratorResidual
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:12:53.232079+00:00
-- url     : https://prove2.me/theorems/bb535d50-1f70-5d4b-a6d2-d580a3a995ed
-- title:
--   Tame Generator Residual
-- statement:
--   Definitions and structural lemmas for Tame Generator Residual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameGeneratorResidual.lean

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyReductionGoodPrimeStatement
import Definitions.hex_83.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReductionTrivialOnWildInertiaStatement
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFrobeniusConjInertiaPowModWildStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.RowTie
end GlobalTheory.RowTie


