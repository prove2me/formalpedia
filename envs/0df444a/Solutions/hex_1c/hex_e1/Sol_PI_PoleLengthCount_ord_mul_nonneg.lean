-- Prove2me | solution 1 for PI.PoleLengthCount.ord_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:04:28.73968+00:00
-- url     : https://prove2.me/submissions/cd5331ee-9693-4d25-95ba-733f782757e8

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_87.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_mul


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
theorem _root_.solution (hC : Q.InCurve) (ζ : PtsG G la) {x y : OsK X la G.w} (hx : 0 ≤ ord (unifO X la G.N) ζ x)
    (hy : 0 ≤ ord (unifO X la G.N) ζ y) : 0 ≤ ord (unifO X la G.N) ζ (x * y) := by
  have := isDVRAt_of_curve Q hC ζ
  have hU := isUnif_of_curve Q hC
  rw [ord_mul ζ hU]
  exact add_nonneg hx hy
end PI.PoleLengthCount
