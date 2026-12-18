-- Prove2me | Definitions.hex_5a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFunctionFlagDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFunctionFlagDegree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T07:01:03.068512+00:00
-- url     : https://prove2.me/theorems/5a505ce9-c987-585e-9647-d59bb814f9f7
-- title:
--   Geometric Function Flag Degree
-- statement:
--   Definitions and structural lemmas for Geometric Function Flag Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFunctionFlagDegree.lean

import Mathlib
import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Definitions.hex_b2.hex_d6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootSymSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.SwapTrue
open scoped Classical


