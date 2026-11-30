-- Prove2me | Definitions.hex_ca.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CloseTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CloseTensor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:28:43.750859+00:00
-- url     : https://prove2.me/theorems/cac902cf-c371-5d76-8d3a-026fa2181be9
-- title:
--   Close Tensor
-- statement:
--   Definitions and structural lemmas for Close Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CloseTensor.lean

import Mathlib
import Definitions.hex_03.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareZeroMoveTensorHolomorphicStatement
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CloseTen
end GlobalTheory.CloseTen


