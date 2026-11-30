-- Prove2me | solution 1 for PI.PoleLengthCount.le_ordA_smul_OsK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:47:38.860132+00:00
-- url     : https://prove2.me/submissions/2628bb21-bb17-45ea-8063-d62d60dbac7b

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_e9.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ordV_smul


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
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) (ζ : PtsG G la) (a : OsK X la G.w) (ha : 0 ≤ ord (unifO X la G.N) ζ a)
    (v : SectionSheafQuotient X la G.w wF) (t : WithTop ℤ) (h : t ≤ Q.ordA ζ v) : t ≤ Q.ordA ζ (a • v) := by
  have := isDVRAt_of_curve Q hC ζ
  have hU := isUnif_of_curve Q hC
  show t ≤ ordV _ ζ Q.e Q.c _
  rw [ordV_smul Q.c ζ hU hC.2.2]
  calc t = 0 + t := (zero_add t).symm
    _ ≤ _ := add_le_add ha h
end PI.PoleLengthCount
