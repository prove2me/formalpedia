-- Prove2me | Definitions.hex_c4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariantStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:05:01.635851+00:00
-- url     : https://prove2.me/theorems/c43e2231-60b1-5ced-8bb5-bde52a7c54c1
-- title:
--   Character Polynomial Coefficients Invariant Statement
-- statement:
--   Definitions and structural lemmas for Character Polynomial Coefficients Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPolynomialCoefficientsInvariantStatement.lean

import Mathlib
import Definitions.hex_ca.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariant
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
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


