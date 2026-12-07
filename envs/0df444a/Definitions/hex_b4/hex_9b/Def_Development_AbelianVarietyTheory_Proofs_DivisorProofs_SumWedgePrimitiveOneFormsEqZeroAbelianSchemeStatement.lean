-- Prove2me | Definitions.hex_b4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:53:57.330489+00:00
-- url     : https://prove2.me/theorems/b49bcadb-5667-5654-87bd-b6033ee72ecf
-- title:
--   Sum Wedge Primitive One Forms Eq Zero Abelian Scheme Statement
-- statement:
--   Definitions and structural lemmas for Sum Wedge Primitive One Forms Eq Zero Abelian Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement.lean

import Mathlib
import Definitions.hex_9b.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianScheme
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory


