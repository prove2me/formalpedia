-- Prove2me | solution 1 for GlobalTheory.HermLB.curveDeg_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:36:01.060299+00:00
-- url     : https://prove2.me/submissions/d0e7a63d-f620-428a-a907-18f01ed8b4f7

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_59.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpaCHessComp
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_37.hex_67.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxA
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Theorems.hex_d2.hex_c1.Thm_GlobalTheory_Cartier_logNorm_ratOfSec
import Theorems.hex_30.hex_00.Thm_GlobalTheory_Weight_nsq_pull_secPull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L : HermLB p} {h : X → ℝ} {Z : Scheme.{0}} (i : Z ⟶ X) [IsIntegral Z]
  [IsLocallyNoetherian Z] (u : L.B.Sec) (hu : genericPoint Z ∈ nonzeroLocus (_root_.GlobalTheory.secPull u i))
namespace GlobalTheory.HermLB
theorem _root_.solution
    (h0 : ∀ σ (y : CxPts (i ≫ p) σ), y ∈ ptsIn _ σ (nonzeroLocus (_root_.GlobalTheory.secPull u i))) :
    (L.restr i).curveDeg (isRatSec_ratOfSec _ hu) =
      ∑ᶠ z, ((divOfSec (L.restr i).isLB _ hu).mult z : ℝ) * Real.log (Nat.card (Z.residueField z)) -
      ∑ᶠ σ, ∑ᶠ y : CxPts (i ≫ p) σ,
        Real.log ((L.φ σ).nsq (secVal p σ u) (PtsOver.map i rfl _ y)) / 2 :=
  congrArg _ (finsum_congr fun σ => finsum_congr fun y => (logNorm_ratOfSec _ (h0 σ y)).trans
    (congrArg (Real.log · / 2) ((L.φ σ).nsq_pull_secPull i rfl u y)))
end GlobalTheory.HermLB
