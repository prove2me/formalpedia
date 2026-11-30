-- Prove2me | Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterion
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterion
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T06:06:59.629796+00:00
-- url     : https://prove2.me/theorems/bdd6db3b-9426-4a81-9f3e-dc5ec3eda163
-- title:
--   Tx Coset Criterion
-- statement:
--   Definitions and structural lemmas for Tx Coset Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxCosetCriterion.lean

import Mathlib
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_SepticCharacterInjective
import Definitions.hex_3c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionTwistTsumNormGe
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfIsMinInClassTwoOfSameClassFour
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_05.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTermStatement
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
namespace GlobalTheory.CosetCrit
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  {N : NumD C} {q : QuadraticMap ℤ N.X ℝ}
end GlobalTheory.CosetCrit


