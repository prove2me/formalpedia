-- Prove2me | Definitions.hex_99.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemOfValNonnegOverCompleteDVR
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemOfValNonnegOverCompleteDVR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:15:56.312499+00:00
-- url     : https://prove2.me/theorems/9973441f-743f-5cd6-88e4-9c83d40def21
-- title:
--   Is Integral Elem Of Val Nonneg Over Complete DVR
-- statement:
--   Definitions and structural lemmas for Is Integral Elem Of Val Nonneg Over Complete DVR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralElemOfValNonnegOverCompleteDVR.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_a9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationOverFiniteDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IntOverCdvr
open IsLocalRing
end GlobalTheory.IntOverCdvr


