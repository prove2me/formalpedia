-- Prove2me | solution 1 for PI.PoleLengthCount.good_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:31.573785+00:00
-- url     : https://prove2.me/submissions/8e417faa-2d32-4b79-a91a-5d86bc21fe62

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Theorems.hex_69.hex_2a.Thm_PI_PoleLengthCount_rD_smul
import Theorems.hex_91.hex_b9.Thm_PI_PoleLengthCount_le_ordA_sum
import Theorems.hex_32.hex_c3.Thm_PI_PoleLengthCount_le_ordA_smul_Op
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_2c.Thm_PI_HJP_sum_eq_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) {T : ℕ} {m : PtsG G la → ℕ} {x : ↥(HK X la G.w wF)} (hx : GoodP Q T m x)
    (r : Op X la G.N) : GoodP Q T m (algebraMap (Op X la G.N) (Kp X la G.N) r • x) := fun β hβ ζ => by
  rw [rD_smul]
  refine le_ordA_sum Q hC ζ _ _ _ fun q hq => le_ordA_smul_Op Q hC ζ _ _ _ (hx q.2 ?_ ζ)
  rw [mem_antidiagonal] at hq
  rw [PI.HJP.sum_eq_degree] at hβ ⊢
  have : Finsupp.degree β = Finsupp.degree q.1 + Finsupp.degree q.2 := by rw [← hq, map_add]
  omega
end PI.PoleLengthCount
