-- Prove2me | Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilIntegralParahoricEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilIntegralParahoricEquivariance
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:40:03.877318+00:00
-- url     : https://prove2.me/theorems/2b4c1e4c-6df4-543f-8d75-53bff80d9f34
-- title:
--   Weil Integral Parahoric Equivariance
-- statement:
--   Definitions and structural lemmas for Weil Integral Parahoric Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilIntegralParahoricEquivariance.lean

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
noncomputable section
namespace GlobalTheory.PD.XCover
variable {d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
end GlobalTheory.PD.XCover


