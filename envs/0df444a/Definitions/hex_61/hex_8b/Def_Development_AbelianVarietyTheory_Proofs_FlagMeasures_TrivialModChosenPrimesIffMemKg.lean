-- Prove2me | Definitions.hex_61.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKg
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:39:27.591748+00:00
-- url     : https://prove2.me/theorems/618b0be3-dd7c-5879-840d-ee39ee5acd6f
-- title:
--   Trivial Mod Chosen Primes Iff Mem Kg
-- statement:
--   Definitions and structural lemmas for Trivial Mod Chosen Primes Iff Mem Kg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialModChosenPrimesIffMemKg.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_89.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemExtIdSmulIff
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
namespace GlobalTheory.RowLev
open Inhab GlobalTheory.Mem.RowsBundle
end GlobalTheory.RowLev


