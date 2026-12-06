-- Prove2me | Definitions.hex_ca.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:59:01.403592+00:00
-- url     : https://prove2.me/theorems/cac02a10-4540-5635-a6dd-4a9502e57a26
-- title:
--   Character Polynomial Coefficients Invariant
-- statement:
--   Definitions and structural lemmas for Character Polynomial Coefficients Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPolynomialCoefficientsInvariant.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_a4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpanStatement
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionRestrictionTwoCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.CharPowExp
open Polynomial
end GlobalTheory.CharPowExp


