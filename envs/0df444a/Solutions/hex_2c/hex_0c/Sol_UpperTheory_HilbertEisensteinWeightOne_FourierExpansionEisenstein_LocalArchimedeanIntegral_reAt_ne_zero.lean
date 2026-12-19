-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral.reAt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:48:43.034186+00:00
-- url     : https://prove2.me/submissions/f71f3ec9-a44c-4614-a2a8-db8a965753ee

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_18.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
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
open NumberField IsDedekindDomain MeasureTheory Set Filter
open GroundTheory.Global GroundTheory.Global.IdeleGroup InfinitePlace InfinitePlace.Completion Formalism.L2.Host UpperTheory.V.Sd
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
theorem _root_.solution (v : InfinitePlace F) {ξ : F} (hξ : ξ ≠ 0) : reAt v ξ ≠ 0 := by
  have hv := IsTotallyReal.isReal v
  have h := NumberField.InfinitePlace.embedding_of_isReal_apply hv ξ
  have h2 : reAt v ξ = NumberField.InfinitePlace.embedding_of_isReal hv ξ := by
    rw [reAt, ← h, Complex.ofReal_re]
  rw [h2]
  exact (map_ne_zero _).2 hξ
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalArchimedeanIntegral
