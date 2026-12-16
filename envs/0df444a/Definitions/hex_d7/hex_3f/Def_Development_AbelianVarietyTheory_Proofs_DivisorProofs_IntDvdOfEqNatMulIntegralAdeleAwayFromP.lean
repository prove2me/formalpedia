-- Prove2me | Definitions.hex_d7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:06:19.007399+00:00
-- url     : https://prove2.me/theorems/d73f6eb5-4bc1-5ee6-a183-82d28a505b5f
-- title:
--   Int Dvd Of Eq Nat Mul Integral Adele Away From P
-- statement:
--   Definitions and structural lemmas for Int Dvd Of Eq Nat Mul Integral Adele Away From P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntDvdOfEqNatMulIntegralAdeleAwayFromP.lean

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LKGeo.IntDvd
open IsDedekindDomain HeightOneSpectrum
end GlobalTheory.LKGeo.IntDvd


