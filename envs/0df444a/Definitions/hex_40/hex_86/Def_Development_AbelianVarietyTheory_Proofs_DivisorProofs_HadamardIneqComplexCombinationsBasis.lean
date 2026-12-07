-- Prove2me | Definitions.hex_40.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HadamardIneqComplexCombinationsBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HadamardIneqComplexCombinationsBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:52:21.925745+00:00
-- url     : https://prove2.me/theorems/40869f88-96fd-54f9-8026-3410c4c1a098
-- title:
--   Hadamard Ineq Complex Combinations Basis
-- statement:
--   Definitions and structural lemmas for Hadamard Ineq Complex Combinations Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HadamardIneqComplexCombinationsBasis.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_49.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Hadamard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace GlobalTheory.HSShort
end GlobalTheory.HSShort


