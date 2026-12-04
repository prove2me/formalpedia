-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd.thetaCIntegrand_mul_diagonalToNormOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:51.185534+00:00
-- url     : https://prove2.me/submissions/14a3d03c-8287-4096-bd96-1fb76f0af3f2

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
import Theorems.hex_77.hex_38.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_Hd_thetaC_scalC_diagonal_mul
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal



set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicThetaSeries GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
theorem _root_.solution (w : InfinitePlace k) (F : (ι → 𝔸[k]) → ℂ)
    (ω : HeckeCharacter k) (t : {r : ℝ // 0 < r}) (ξ : kˣ) (u : normOneSubgroup k) :
    thetaCIntegrand w F ω t (u * diagonalToNormOne k ξ) = thetaCIntegrand w F ω t u := by
  unfold thetaCIntegrand
  have hc : ((u * diagonalToNormOne k ξ : normOneSubgroup k) : IdeleGroup k) =
      IdeleGroup.diagonal k ξ * (u : IdeleGroup k) := by
    rw [Subgroup.coe_mul, mul_comm]
    rfl
  rw [hc, ← mul_assoc, mul_comm (moduleSection w t), mul_assoc, thetaC_scalC_diagonal_mul, map_mul,
    HeckeCharacter.toIdele_diagonal, one_mul]
end GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
