-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.dominating_function_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T18:16:27.376172+00:00
-- url     : https://prove2.me/submissions/cc6e69e6-58d2-4d64-b87b-3af0f2853f0a

import Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
import Definitions.hex_70.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_GaussianWeightRealNonneg
import Theorems.hex_06.hex_e6.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharpolyCoeffsInSubalgebra_gaussian_weight_real_nonneg
import Theorems.hex_6d.hex_c5.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharpolyCoeffsInSubalgebra_mem_one_of_condA
import Theorems.hex_21.hex_ed.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharpolyCoeffsInSubalgebra_standard_hermitian_apply
import Theorems.hex_d5.hex_e2.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharpolyCoeffsInSubalgebra_cosetIndicator_one_of_mem
import Theorems.hex_44.hex_09.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharpolyCoeffsInSubalgebra_cosetIndicator_real
import Theorems.hex_7e.hex_76.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_CharpolyCoeffsInSubalgebra_arch_norm
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_78.hex_37.Thm_Formalism_L2_Ker_Test_standard_hermitian_apply
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat
import Theorems.hex_9d.hex_a5.Thm_GroundTheory_Global_schwartzBruhatTensor_mem
import Theorems.hex_49.hex_2b.Thm_PIW_AdelicOrbitU_norm_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical nonZeroDivisors
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open L5 CharpolyCoeffsInSubalgebra
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
theorem _root_.solution : P5dom := by
  intro F _ _ _
  refine ⟨schwartzBruhatTensor_mem _ (cosetIndicator_mem_finiteSchwartzBruhat _ _), ?_, ?_⟩
  · intro x
    obtain ⟨r, hr, hr'⟩ := gaussian_weight_real_nonneg (homeomorphMixedSpace F x.1)
    obtain ⟨s, hs, hs'⟩ := cosetIndicator_real (F := F) x.2
    rw [standard_hermitian_apply, hr', hs', ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr hs)]
  · intro c A Z Z' h1 h2
    unfold kernF
    split_ifs with h
    · rw [norm_mul, Circle.norm_coe, mul_one, standard_hermitian_apply, standard_hermitian_apply, norm_mul, norm_mul,
        cosetIndicator_one_of_mem (mem_one_of_condA h.1), cosetIndicator_one_of_mem (h2 h.2), norm_one, mul_one,
        mul_one, h1]
      exact arch_norm A Z
    · rw [mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
