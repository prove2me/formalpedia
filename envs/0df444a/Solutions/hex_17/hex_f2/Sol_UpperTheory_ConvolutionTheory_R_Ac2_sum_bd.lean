-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R.Ac2.sum_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:15:08.915486+00:00
-- url     : https://prove2.me/submissions/496b66d7-c743-4a39-810d-fad3f6cb95cf

import Definitions.hex_ef.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AnalyticSeries_NeZeroOne
import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym
import Definitions.hex_78.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_AbsCount2
import Theorems.hex_f5.hex_d7.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Meas_card
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R UpperTheory.ConvolutionTheory.R.Ac2
open PositivityTheory.RgJS UpperTheory.ConvolutionTheory.Rs
namespace UpperTheory.ConvolutionTheory.R.Ac2
theorem _root_.solution {I : Type} (s : Finset I) (P : I → Prop) [DecidablePred P] (a M : I → ℝ) (L : ℝ)
    (h : ∀ i, |a i - (if P i then L else 0)| ≤ M i) : |∑ i ∈ s, a i - (s.filter P).card * L| ≤ ∑ i ∈ s, M i := by
  have e : ((s.filter P).card : ℝ) * L = ∑ i ∈ s, if P i then L else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [e, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
end UpperTheory.ConvolutionTheory.R.Ac2
