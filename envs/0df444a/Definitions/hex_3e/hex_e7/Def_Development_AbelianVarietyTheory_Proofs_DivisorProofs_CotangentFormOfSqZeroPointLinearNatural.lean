-- Prove2me | Definitions.hex_3e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentFormOfSqZeroPointLinearNatural
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentFormOfSqZeroPointLinearNatural
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:10.070792+00:00
-- url     : https://prove2.me/theorems/3ee77308-b740-51fd-8435-e6811cfc34c2
-- title:
--   Cotangent Form Of Sq Zero Point Linear Natural
-- statement:
--   Definitions and structural lemmas for Cotangent Form Of Sq Zero Point Linear Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentFormOfSqZeroPointLinearNatural.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_bf.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmul
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SqZeroPt
end GlobalTheory.SqZeroPt


