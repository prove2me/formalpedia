-- Prove2me | Definitions.hex_8b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDualStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:31.363951+00:00
-- url     : https://prove2.me/theorems/8b680687-f747-5126-ac80-a5d8ee78629c
-- title:
--   Poincare De Rham Duality Of Hodge De Rham Dual Statement
-- statement:
--   Definitions and structural lemmas for Poincare De Rham Duality Of Hodge De Rham Dual Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareDeRhamDualityOfHodgeDeRhamDualStatement.lean

import Mathlib
import Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityOfHodgeDeRhamDual
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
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


