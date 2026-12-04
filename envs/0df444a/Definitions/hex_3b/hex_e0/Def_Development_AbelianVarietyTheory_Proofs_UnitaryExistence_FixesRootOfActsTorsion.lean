-- Prove2me | Definitions.hex_3b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FixesRootOfActsTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FixesRootOfActsTorsion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:35.720682+00:00
-- url     : https://prove2.me/theorems/3be0e0fe-137a-5dc6-b0f0-a32a6a2f0c4b
-- title:
--   Fixes Root Of Acts Torsion
-- statement:
--   Definitions and structural lemmas for Fixes Root Of Acts Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FixesRootOfActsTorsion.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FieldFixesCurve
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CmHostRootComplexEqPmSqrt
import Definitions.hex_e7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugation
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_32.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmActionPolarisedCurveAdjointConj
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat GlobalTheory.IndefiniteRowSideFullHecke
open scoped CategoryTheory.Obj
namespace GlobalTheory.CurveConjCompare
open CurveEndo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CurveConjCompare


