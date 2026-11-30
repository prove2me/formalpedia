-- Prove2me | Definitions.hex_3a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergVacuumProjectionRootOfUnityPhases
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergVacuumProjectionRootOfUnityPhases
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:32:36.514362+00:00
-- url     : https://prove2.me/theorems/3a6bdf48-3278-52de-9d88-24686d84daad
-- title:
--   Heisenberg Vacuum Projection Root Of Unity Phases
-- statement:
--   Definitions and structural lemmas for Heisenberg Vacuum Projection Root Of Unity Phases, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/HeisenbergVacuumProjectionRootOfUnityPhases.lean

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_44.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUniqueStatement
import Definitions.hex_94.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComplexPhaseCalculusRootOfUnityStatement
import Definitions.hex_fa.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsCosetQuadraticPhaseTestFunctionConjCharacterMuStatement
import Definitions.hex_7b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatIntegralGaussianShapeRootOfUnityPhStatement
import Definitions.hex_6a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualVacuumGaussianShapeRootOfUnityPhasesStatement
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_VacuumTensorLatticeFixedRationalHeisenbergStatement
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
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
namespace GlobalTheory.Phase.Proj
section General
variable {α β : Type} [Fintype α] [Fintype β]
end General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
end GlobalTheory.Phase.Proj


