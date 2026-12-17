-- Prove2me | Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:34.530571+00:00
-- url     : https://prove2.me/theorems/9c1b712e-94c2-501e-bc32-6914118cfb16
-- title:
--   Poincare De Rham Duality Of Hodge De Rham Dual
-- statement:
--   Definitions and structural lemmas for Poincare De Rham Duality Of Hodge De Rham Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareDeRhamDualityOfHodgeDeRhamDual.lean

import Mathlib
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
import Definitions.hex_d6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPairingPerfectOrthogonalOfKernelsZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PoincareDeRhamDualityProof
end GlobalTheory.PoincareDeRhamDualityProof


