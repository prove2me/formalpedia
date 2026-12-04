-- Prove2me | solution 1 for Formalism.L2.Th1.Top.matrix_entries_all_disc_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:30:11.317694+00:00
-- url     : https://prove2.me/submissions/620d0614-9e0c-43a7-bba9-2d7a95b472ed

import Definitions.hex_08.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryInt7
import Definitions.hex_45.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussEveryOrth7
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
import Definitions.hex_c2.hex_03.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_EvenDegreeWeightBounds
import Theorems.hex_af.hex_bf.Thm_Formalism_DworkPowerSeriesWeights_OddLevelGainBounds_thmAEntry7
import Theorems.hex_71.hex_dd.Thm_Formalism_L2_Th1_CM_cm2
import Theorems.hex_5b.hex_ff.Thm_Formalism_L2_Th1_CM_cm3
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_85.hex_1c.Thm_Formalism_L2_Th1_D_FAux_ffs
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe
import Theorems.hex_94.hex_1f.Thm_Formalism_L2_Th1_D_first_level_on_curve
import Theorems.hex_16.hex_f9.Thm_P2M_Formalism_L2_Th1_D_CohomologyFunctoriality__thetaForm_1044c08ab08b
import Theorems.hex_00.hex_c8.Thm_ReciprocityTheory_ChartRestriction_L1_cm2
import Theorems.hex_5d.hex_b8.Thm_ReciprocityTheory_ChartRestriction_L1_cm3
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.D
open Formalism.L2.Th1.CM (cm2 cm3 cm4)
namespace Formalism.L2.Th1.Top
theorem _root_.solution : ThmAEntryAll7 := by
  intro l _ _ g2 g3 ε hg2 hg3 hε hth σ hσ F hF s2 hN d N0 N1 _ hd2 hde hN0 ιr _ _ om oms hO hT hζ U0 Φ hU0
    hΦ0 hΦ TT colN p hp hp1 I nu1 nu2 size h1 h2 h3 hJ δ hδ
  obtain ⟨a1, a2, -⟩ := FAux.ffs l first_level_on_curve g2 g3 ε hg2 hg3 hε hth σ hσ F hF s2 hN
  obtain ⟨K1, ζ, be, g, U, hK1, hζ', hbe, hg0, hg, hUi, heq⟩ := CohomologyFunctoriality₂.thetaForm l (CM.MaximalUnramifiedExtension l) σ hσ
    (CM.MaximalUnramifiedExtension l).subtype (FAux.norm_coe l) F hF _ a1 a2 d N0 N1 hd2 hde ιr om oms hO hT hζ U0 Φ hU0 hΦ0 hΦ
  rw [heq]
  exact Formalism.DworkPowerSeriesWeights.OddLevelGainBounds.thmAEntry7 l d N0 N1 hσ.2.1 hd2 hde hN0 K1 hK1 ζ hζ' be hbe g hg0 hg U hUi (-1)
    (Or.inr rfl) TT colN p hp hp1 I nu1 nu2 size h1 h2 h3 hJ δ hδ
end Formalism.L2.Th1.Top
