-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kp_charZero__7a1e68c4213f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:12:53.1428+00:00
-- url     : https://prove2.me/submissions/7f0f83b7-da07-4e19-8dd5-f54f95ba78af

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_0f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Kl_charZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open MvPolynomial
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  (wF : WeightFamilies.Wt D j) (T : ℕ)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution : CharZero (Kp X la N) :=
  have := Kl_charZero X la
  charZero_of_injective_algebraMap (algebraMap (X.Kl la) (Kp X la N)).injective
end Formalism.MainNotions.Gaps.EtaleWeightGaps
