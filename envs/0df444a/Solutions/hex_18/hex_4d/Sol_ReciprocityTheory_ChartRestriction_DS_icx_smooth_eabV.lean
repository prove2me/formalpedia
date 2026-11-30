-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.icx_smooth_eabV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:57:08.284998+00:00
-- url     : https://prove2.me/submissions/b7699110-181a-4a7d-ac33-30e71a9aad26

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_ca.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Resolvent
import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_10.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Gelfand
import Definitions.hex_60.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_AntiEIsGlRep
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Theorems.hex_0e.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_smc_cpart
import Theorems.hex_68.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_smoothOnGV_add
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_smoothOnGV_rdV
import Theorems.hex_c9.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_smoothOnGV_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : S7.SmoothOnGV ε f) (a b : Fin n) :
    S7.SmoothOnGV ε (S7.EabV ε a b f) := by
  obtain ⟨h1, h2, -, -⟩ := smc_cpart (ε := ε) (Matrix.single a b 1)
  exact smoothOnGV_add (smoothOnGV_rdV hf h1) (smoothOnGV_smul Complex.I (smoothOnGV_rdV hf h2))
end ReciprocityTheory.ChartRestriction.DS
