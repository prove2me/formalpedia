-- Prove2me | Definitions.hex_0e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfectPairOfGeometricFibresStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfectPairOfGeometricFibresStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:37:58.385053+00:00
-- url     : https://prove2.me/theorems/0efcd1e4-c14e-57fe-952c-01b27e656af9
-- title:
--   Is Perfect Pair Of Geometric Fibres Statement
-- statement:
--   Definitions and structural lemmas for Is Perfect Pair Of Geometric Fibres Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerfectPairOfGeometricFibresStatement.lean

import Mathlib
import Definitions.hex_b5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerfectPairOfGeometricFibres
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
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


