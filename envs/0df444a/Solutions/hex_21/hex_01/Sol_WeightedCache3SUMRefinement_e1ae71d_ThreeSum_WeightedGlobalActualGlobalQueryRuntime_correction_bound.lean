-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime.correction_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T19:54:35.758867+00:00
-- url     : https://prove2.me/submissions/97f63dc7-bb6f-4d50-baf1-c30fc44e63f5

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_11.hex_0e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualColoredRuntime
import Definitions.hex_c9.hex_94.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryUniformQueryTime
import Definitions.hex_82.hex_f3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualGlobalQueryRuntime
import Theorems.hex_2a.hex_81.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualGlobalQueryRuntime_charged_query_product
import Theorems.hex_7a.hex_9f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualGlobalQueryRuntime_correction_polynomial
import Theorems.hex_b4.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualGlobalQueryRuntime_extraCoefficient_nonneg
import Theorems.hex_18.hex_aa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_3b.hex_4b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalSignedPadding_padded_length_proper


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
open Light Real Filter StageBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalNativeCompleteFrontend
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalActualColoredRuntime
open WeightedGlobalOversizePrime WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale WeightedGlobalEntropyRates
open scoped Topology BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
theorem _root_.solution {K k b m F β κ n D E B Hdet : ℕ}
    (maps : Fin F→Weight m (nativePrime K m)) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (S : State K m) (H : Fits (k:=k) maps Q (zeroState S) β κ n D E B)
    (hK : 0<K) (hk : 0<k) (hgood : GoodBlock K m) (hn : 1<n)
    (hF : F≤(nativeFamily K m k).length) (hb : WeightedGlobalActualPrefixRuntime.localFactor m≤b)
    (hquery : (queryCap S n:ℝ)≤(WeightedGlobalUniformQueryTime.coefficient m D E κ:ℝ)*
      (S.arena.J+1:ℕ)^3*WeightedGlobalCountFrontendBudget.envelope m (radixLength m n))
    (c d : ℕ) (hpoly : b≤c*(fixedLength m+1)^d)
    (hcharge : fullExponent K k c d m≤WeightedGlobalCountFrontendBudget.frontendExponent) :
    (totalCorrection k F Hdet S n:ℝ)≤
      extraCoefficient K k c d m F D E κ B Hdet*(J m β κ n+1:ℕ)^10*
        (2:ℝ)^J m β κ n*(n:ℝ)^WeightedGlobalCountFrontendBudget.frontendExponent:=by
  have hd : S.arena.J=J m β κ n:=H.dimension
  have hJ : radixLength m n≤S.arena.J:=by
    rw [hd]
    exact (WeightedGlobalSignedPadding.padded_length_proper β (n^κ) (radixLength m n)).le
  have hc:=correction_polynomial (k:=k) (F:=F) (Hdet:=Hdet) S hJ
  have hc' : (totalCorrection k F Hdet S n:ℝ)≤
      ((16*menuCoefficient K (nativePrime K m)+(TernaryMomentSchedule.channels (2*Hdet+1)).length:ℕ):ℝ)*
        (S.arena.J+1:ℕ)^7*(wantedCap K k m F n S.arena.J*queryCap S n:ℕ):=by exact_mod_cast hc
  have hp:=charged_query_product maps Q S H hK hk hgood hn hF hb hquery c d hpoly
  have hs:=mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤
      ((16*menuCoefficient K (nativePrime K m)+(TernaryMomentSchedule.channels (2*Hdet+1)).length:ℕ):ℝ)*
        (S.arena.J+1:ℕ)^7 by positivity)
  have hmain : (totalCorrection k F Hdet S n:ℝ)≤
      extraCoefficient K k c d m F D E κ B Hdet*(S.arena.J+1:ℕ)^10*
        (2:ℝ)^S.arena.J*(n:ℝ)^fullExponent K k c d m:=by
    apply (hc'.trans hs).trans_eq
    unfold extraCoefficient
    ring
  have hpow:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by exact_mod_cast hn.le) hcharge
  have hx:=mul_le_mul_of_nonneg_left hpow (show (0:ℝ)≤
    extraCoefficient K k c d m F D E κ B Hdet*(S.arena.J+1:ℕ)^10*(2:ℝ)^S.arena.J by
      positivity [extraCoefficient_nonneg K k c d m F D E κ B Hdet])
  rw [←hd]
  exact hmain.trans hx
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
