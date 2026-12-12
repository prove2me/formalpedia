-- Prove2me | Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyFiniteHomKernelKilledByNat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyFiniteHomKernelKilledByNat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:31.10699+00:00
-- url     : https://prove2.me/theorems/1e1a5cc5-7183-51ae-937a-ac8622543751
-- title:
--   Abelian Variety Finite Hom Kernel Killed By Nat
-- statement:
--   Definitions and structural lemmas for Abelian Variety Finite Hom Kernel Killed By Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyFiniteHomKernelKilledByNat.lean

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f0.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteGroupHomKernelPullback
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.KerKill
end GlobalTheory.AV.KerKill


