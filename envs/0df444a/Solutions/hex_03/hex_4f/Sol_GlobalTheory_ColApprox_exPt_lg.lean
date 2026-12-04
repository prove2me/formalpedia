-- Prove2me | solution 1 for GlobalTheory.ColApprox.exPt_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:56:06.180108+00:00
-- url     : https://prove2.me/submissions/f35e004a-8df3-4871-8192-19bc1a9835ed

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_37.hex_5d.Thm_GlobalTheory_FGDepth_subst_lg_expOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
variable {v : AddValuation C (WithTop ℝ)} (L : LogFGL v d)
namespace GlobalTheory.ColApprox
theorem _root_.solution {a : Fin d → MvPowerSeries τ C} (ha : NC a) : exPt L (fun e => subst a (L.lg e)) = a := by
  have hs := hasSubst_of_constantCoeff_zero ha
  funext e
  unfold exPt
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero L.lg_const) hs, subst_lg_expOf, subst_X hs]
end GlobalTheory.ColApprox
