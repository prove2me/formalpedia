-- Prove2me | Definitions.hex_35.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValueStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:33:04.616788+00:00
-- url     : https://prove2.me/theorems/35e4c366-c9d1-4be3-8fa3-4c8da2441a7b
-- title:
--   Partial Zeta Const Term Eq Rational Value Statement
-- statement:
--   Definitions and structural lemmas for Partial Zeta Const Term Eq Rational Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaConstTermEqRationalValueStatement.lean

import Mathlib
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValue
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors


