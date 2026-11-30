-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.icx_eabV_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:57:04.188547+00:00
-- url     : https://prove2.me/submissions/42ca9fca-ff5a-4804-a83a-3f425da4bbe7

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
import Theorems.hex_b0.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_rdV_add_smul_fun
import Theorems.hex_0e.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_smc_cpart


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
theorem _root_.solution {f f' : Matrix (Fin n) (Fin n) ℂ → E} (hf : S7.SmoothOnGV ε f)
    (hf' : S7.SmoothOnGV ε f') (c : ℂ) (a b : Fin n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    S7.EabV ε a b (fun h => f h + c • f' h) g = S7.EabV ε a b f g + c • S7.EabV ε a b f' g := by
  obtain ⟨h1, h2, -, -⟩ := smc_cpart (ε := ε) (Matrix.single a b 1)
  show S7.RdV (S7.cpart1 ε (Matrix.single a b 1)) (fun h => f h + c • f' h) g +
      Complex.I • S7.RdV (S7.cpart2 ε (Matrix.single a b 1)) (fun h => f h + c • f' h) g =
    (S7.RdV (S7.cpart1 ε (Matrix.single a b 1)) f g + Complex.I • S7.RdV (S7.cpart2 ε (Matrix.single a b 1)) f g) +
      c • (S7.RdV (S7.cpart1 ε (Matrix.single a b 1)) f' g +
        Complex.I • S7.RdV (S7.cpart2 ε (Matrix.single a b 1)) f' g)
  rw [rdV_add_smul_fun hf hf' c h1 hg, rdV_add_smul_fun hf hf' c h2 hg, smul_add, smul_add,
    smul_comm c Complex.I]
  abel
end ReciprocityTheory.ChartRestriction.DS
