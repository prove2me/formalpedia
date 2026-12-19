-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharpolyCoeffsInSubalgebra.place_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:18:46.057271+00:00
-- url     : https://prove2.me/submissions/8508af02-5798-43ed-993d-5be4b15ad87b

import Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
import Definitions.hex_70.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_GaussianWeightRealNonneg
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_41.hex_c8.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_add
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_Cris_ChernExists_exp_add
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharpolyCoeffsInSubalgebra
open L5
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharpolyCoeffsInSubalgebra
theorem _root_.solution (a z : ℝ) :
    |a + z| * Real.exp (-Real.pi * (a ^ 2 + z ^ 2)) ≤
      ((1 + a ^ 2) * Real.exp (-Real.pi * a ^ 2)) * ((1 + z ^ 2) * Real.exp (-Real.pi * z ^ 2)) := by
  have he : Real.exp (-Real.pi * (a ^ 2 + z ^ 2)) = Real.exp (-Real.pi * a ^ 2) * Real.exp (-Real.pi * z ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : |a + z| ≤ (1 + a ^ 2) * (1 + z ^ 2) := by
    have e1 := sq_abs a
    have e2 := sq_abs z
    have e3 := sq_nonneg (abs a - 1 / 2)
    have e4 := sq_nonneg (abs z - 1 / 2)
    have e5 := mul_nonneg (sq_nonneg a) (sq_nonneg z)
    have e6 := abs_add_le a z
    nlinarith
  rw [he]
  have hp1 := Real.exp_pos (-Real.pi * a ^ 2)
  have hp2 := Real.exp_pos (-Real.pi * z ^ 2)
  calc |a + z| * (Real.exp (-Real.pi * a ^ 2) * Real.exp (-Real.pi * z ^ 2))
      ≤ ((1 + a ^ 2) * (1 + z ^ 2)) * (Real.exp (-Real.pi * a ^ 2) * Real.exp (-Real.pi * z ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.CharpolyCoeffsInSubalgebra
