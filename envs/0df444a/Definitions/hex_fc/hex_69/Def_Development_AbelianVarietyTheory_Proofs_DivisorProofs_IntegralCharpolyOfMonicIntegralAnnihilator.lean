-- Prove2me | Definitions.hex_fc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharpolyOfMonicIntegralAnnihilator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharpolyOfMonicIntegralAnnihilator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:15:33.59222+00:00
-- url     : https://prove2.me/theorems/fc69a3e9-cc32-5e04-bf9a-2ad342e4ee6e
-- title:
--   Integral Charpoly Of Monic Integral Annihilator
-- statement:
--   Definitions and structural lemmas for Integral Charpoly Of Monic Integral Annihilator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCharpolyOfMonicIntegralAnnihilator.lean

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_0d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDvdPowFinrankOfAevalEqZero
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
open Polynomial
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


