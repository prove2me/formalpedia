-- Prove2me | solution 1 for UpperTheory.Lit.HoweDuality.thetaLift_gl_of_zelevinsky_classification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:40:49.030601+00:00
-- url     : https://prove2.me/submissions/b9b22573-ad92-484f-ab51-d77b2e4d431a

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_ff.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MingZel
import Definitions.hex_0b.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftGeneralLinearStatement
import Definitions.hex_8d.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftGlOfZelevinskyClassification
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_31.hex_72.Thm_GlobalTheory_geometricLemmaFiltration_unconditional
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_geometricLemma_of_filtration
import Theorems.hex_b4.hex_91.Thm_UpperTheory_Lit_HoweDuality_lift_of_irr
import Theorems.hex_cd.hex_78.Thm_UpperTheory_Lit_Mix_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.Published ValuativeRel PositivityTheory.Tls2.Ming3 PositivityTheory.Rg.Ming
open scoped TensorProduct
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality
namespace UpperTheory.Lit.HoweDuality
theorem _root_.solution (hZ : ZelevinskyPolynomialRing) : _root_.GlobalTheory.ThetaLiftGL.ThetaLiftGeneralLinearStatement :=
  fun hBZ _ k _ _ _ _ r t μ V _ _ W _ _ σ π hrt hμs hμu hσs hσi hσu hπs hπi hθ =>
    lift_of_irr k r t μ V W σ π hrt hμs hμu hσu hπs hπi
      (UpperTheory.Lit.Mix.top (GlobalTheory.geometricLemma_of_filtration hBZ GlobalTheory.geometricLemmaFiltration_unconditional) hBZ hZ
        k r t V σ μ hrt hσs hσi hσu hμs hμu) hθ
end UpperTheory.Lit.HoweDuality
