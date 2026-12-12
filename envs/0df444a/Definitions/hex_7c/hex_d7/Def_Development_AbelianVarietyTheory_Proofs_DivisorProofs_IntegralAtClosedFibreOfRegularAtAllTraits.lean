-- Prove2me | Definitions.hex_7c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:52.993311+00:00
-- url     : https://prove2.me/theorems/7cd78692-53c4-5362-87f9-cddc3262f5ff
-- title:
--   Integral At Closed Fibre Of Regular At All Traits
-- statement:
--   Definitions and structural lemmas for Integral At Closed Fibre Of Regular At All Traits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAtClosedFibreOfRegularAtAllTraits.lean

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmoothStatement
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatioStatement
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfSmoothOverModificationStatement
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulIsIntegralElemOfForallDiscreteValuationStatement
import Definitions.hex_32.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtBasicOpenOfIntegralMulChartValueStatement
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemDominatingValuationSubringStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


