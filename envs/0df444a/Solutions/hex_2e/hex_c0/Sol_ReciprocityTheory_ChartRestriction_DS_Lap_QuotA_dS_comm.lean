-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.dS_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:31:02.246308+00:00
-- url     : https://prove2.me/submissions/22771ac3-2a15-4e01-bfe5-739e4f030e3a

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_fa.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_exp_smul_mem_UJset
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (P : H →L[ℂ] H)
    (hP : ∀ g ∈ UJset ε, ∀ v : H, P (σ g v) = σ g (P v)) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (v : smD ε σ) : dS σ X (P v) = P (dS σ X v) := by
  have hf := (isDerivedOn_smE hσ).deriv X hX v
  have heq : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (P v)) =
      fun t : ℝ => P (σ (NormedSpace.exp ((t : ℂ) • X)) v) :=
    funext fun t => (hP _ (exp_smul_mem_UJset hX t) v).symm
  unfold dS
  rw [heq, hf.deriv]
  exact ((P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf).deriv
end ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
