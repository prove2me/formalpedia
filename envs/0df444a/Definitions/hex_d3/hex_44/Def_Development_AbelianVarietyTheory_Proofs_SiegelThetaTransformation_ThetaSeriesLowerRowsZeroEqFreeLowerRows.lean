-- Prove2me | Definitions.hex_d3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesLowerRowsZeroEqFreeLowerRows
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesLowerRowsZeroEqFreeLowerRows
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:32:38.8475+00:00
-- url     : https://prove2.me/theorems/d344ba05-b8c5-4452-881a-96d941c2d315
-- title:
--   Theta Series Lower Rows Zero Eq Free Lower Rows
-- statement:
--   Definitions and structural lemmas for Theta Series Lower Rows Zero Eq Free Lower Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaSeriesLowerRowsZeroEqFreeLowerRows.lean

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_f4.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactorStatement
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaHeisenbergUnitaryColumnChangeStatement
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRowHighestHarmonicPolyDerivUnitaryActionStatement
import Definitions.hex_aa.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCmFieldGeneratorAtPrimesDividingStatement
import Definitions.hex_32.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandardStatement
import Definitions.hex_94.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunctionStatement
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.DiagFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
end GlobalTheory.Dict.DiagFree


