-- Prove2me | Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T15:29:01.198813+00:00
-- url     : https://prove2.me/theorems/e217088a-43d2-50e5-92a5-8741511f1531
-- title:
--   Image Le Clos Gen
-- statement:
--   Definitions and structural lemmas for Image Le Clos Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ImageLeClosGen.lean

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff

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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem smooth_of_comm (P : H →L[ℂ] H) (hP : ∀ g ∈ UJset ε, ∀ v : H, P (σ g v) = σ g (P v)) {v : H}
    (hv : v ∈ smD ε σ) : P v ∈ smD ε σ := by
  rw [mem_smD_iff] at hv ⊢
  intro g₀ hg₀
  obtain ⟨U, F, hU, hg, hF, hEq⟩ := hv g₀ hg₀
  refine ⟨U, fun g => P (F g), hU, hg, (P.restrictScalars ℝ).contDiff.comp_contDiffOn hF, fun g hgU hgJ => ?_⟩
  show σ g (P v) = P (F g)
  rw [← hEq g hgU hgJ]
  exact (hP g hgJ v).symm
section Generic
variable {n : ℕ} {ε : Fin n → Bool}
def projSm (P : L2 ε →L[ℂ] L2 ε) (hP : ∀ g ∈ UJset ε, ∀ v : L2 ε, P (rreg ε g v) = rreg ε g (P v)) :
    smD ε (rreg ε) →ₗ[ℂ] smD ε (rreg ε) :=
  LinearMap.codRestrict (smD ε (rreg ε)) (P.toLinearMap ∘ₗ (smD ε (rreg ε)).subtype)
    (fun v => smooth_of_comm P hP v.2)
end Generic
end ReciprocityTheory.ChartRestriction.DS.Lap.QuotA


