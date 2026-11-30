-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Chg.GenFib.xPt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:53:39.093309+00:00
-- url     : https://prove2.me/submissions/17db4980-b283-4348-82e2-0cb4107f52f5

import Mathlib
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_2c.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowOfMemCellSec
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
import Theorems.hex_b4.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Chg_GenFib_tv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.GenFib
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
variable {K : Type} {J : K → Type} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Chg.GenFib
theorem _root_.solution {y : (Σ k, J k) → Ω} {p : Σ k, J k} (h : y p ≠ 0) : xPt y p ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).2 h) (tv_ne_zero _)
end GlobalTheory.CompanionTheory.Ar.Chg.GenFib
