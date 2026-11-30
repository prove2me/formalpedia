-- Prove2me | solution 1 for Formalism.MainNotions.BesselDiscreteSeries.isPsiFor_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:47:42.832239+00:00
-- url     : https://prove2.me/submissions/0c977ed7-0111-4563-88cb-745eab5d5378

import Definitions.hex_3c.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_InfCharDSGOf
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
import Definitions.hex_1e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AnyCap
import Definitions.hex_96.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopCap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Theorems.hex_35.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_casimir
import Theorems.hex_d3.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_continuousOn
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_equiv
import Theorems.hex_de.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_one
import Theorems.hex_75.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_smooth
import Theorems.hex_83.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_compact
import Theorems.hex_b5.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_eps_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace Formalism.MainNotions.BesselDiscreteSeries
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hpq : pOf ε = 0 ∨ qOf ε = 0)
    (T : S7.KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : S7.IsMu lam μ) :
    IsPsiFor ε lam T (S7.PsiM T μ) := by
  refine ⟨fun k₁ k₂ g hg => S7.psiM_equiv T μ k₁ k₂ hg, S7.psiM_one T μ, S7.psiM_smooth T μ hμ,
    fun g hg => S7.psiM_casimir T μ hμ hg, fun ν hν => ?_⟩
  haveI : CompactSpace (S7.UJ ε) := cmpt_compact (cmpt_eps_eq hpq)
  haveI := hν
  haveI : IsFiniteMeasure ν := inferInstance
  have hc : Continuous (fun g : S7.UJ ε => S7.PsiM T μ (S7.toM g)) :=
    (S7.psiM_continuousOn T μ hμ).comp_continuous (Units.continuous_val.comp continuous_subtype_val)
      (fun g => g.2)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun g => hC g (Set.mem_univ _))
end Formalism.MainNotions.BesselDiscreteSeries
