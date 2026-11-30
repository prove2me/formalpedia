-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.icxGood_eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:05:18.657334+00:00
-- url     : https://prove2.me/submissions/e2e4423b-659d-4681-a619-dcdd16cc59ba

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
import Theorems.hex_18.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_icx_smooth_eabV
import Theorems.hex_0e.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eabV_clm
import Theorems.hex_c9.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_isSmoothL2_congr
import Theorems.hex_9e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_rightDerivative_toL2
import Theorems.hex_66.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_congr_of_forall_inUJ_eq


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
variable {φ : E →L[ℂ] ℂ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {x : smD ε (rreg ε)} {Φ : Matrix (Fin n) (Fin n) ℂ → E} (hx : IcxGood ε φ x Φ) (a b : Fin n) :
    IcxGood ε φ (smE ε (rreg ε) a b x) (S7.EabV ε a b Φ) := by
  have hc : ∀ g, inUJ ε g → Formalism.REAL.Eab ε a b (fun g => φ (Φ g)) g = φ (S7.EabV ε a b Φ g) :=
    fun g hg => icx_eabV_clm φ hx.1 a b hg
  refine ⟨icx_smooth_eabV hx.1 a b, isSmoothL2_congr (hx.2.1.Eab a b) hc, ?_⟩
  have e : x = ⟨toL2 ε (fun g => φ (Φ g)), toL2_mem_smD_of_isSmoothL2 hx.2.1⟩ := Subtype.ext hx.2.2
  rw [e, rightDerivative_toL2 hx.2.1 a b]
  exact toL2_congr_of_forall_inUJ_eq hc
end ReciprocityTheory.ChartRestriction.DS
