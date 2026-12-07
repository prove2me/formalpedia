-- Prove2me | Definitions.hex_6f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:50.854381+00:00
-- url     : https://prove2.me/theorems/6fd666ea-f197-5243-9e2a-c549037ae4b7
-- title:
--   Abelian Scheme Global One Forms Closed
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Global One Forms Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeGlobalOneFormsClosed.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_b4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWedgePrimitiveOneFormsEqZeroAbelianSchemeStatement
import Definitions.hex_fd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorDerivGlobalOneFormEqSumWedgeStatement
import Definitions.hex_55.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorDerivSumWedgeSemilinearPullbackStatement
import Definitions.hex_6f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsPrimitiveStatement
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
namespace GlobalTheory.AbCoh
end GlobalTheory.AbCoh


