-- Prove2me | Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioLinear
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioLinear
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:03:17.37349+00:00
-- url     : https://prove2.me/theorems/aaeafe83-af27-57de-b694-adc284208dd2
-- title:
--   FRatio Linear
-- statement:
--   Definitions and structural lemmas for FRatio Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FRatioLinear.lean

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.EtProj.RatLin
open GlobalTheory.ProjSpace GlobalTheory.ProjFrac MvPolynomial
end GlobalTheory.EtProj.RatLin


