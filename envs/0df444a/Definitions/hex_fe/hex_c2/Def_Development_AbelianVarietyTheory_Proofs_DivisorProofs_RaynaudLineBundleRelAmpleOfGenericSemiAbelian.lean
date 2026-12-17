-- Prove2me | Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudLineBundleRelAmpleOfGenericSemiAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudLineBundleRelAmpleOfGenericSemiAbelian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:03:28.319245+00:00
-- url     : https://prove2.me/theorems/fec2b1c6-6357-5648-a41d-55004cc73d2a
-- title:
--   Raynaud Line Bundle Rel Ample Of Generic Semi Abelian
-- statement:
--   Definitions and structural lemmas for Raynaud Line Bundle Rel Ample Of Generic Semi Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudLineBundleRelAmpleOfGenericSemiAbelian.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_47.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfPull
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleSymmetricLineBundleSemiAbelianStatement
import Definitions.hex_52.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfLbPowLbIsoLinComb
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalCoverSymmBundlePowerDecompositStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AmpleGenericSemiAb
end GlobalTheory.AmpleGenericSemiAb


