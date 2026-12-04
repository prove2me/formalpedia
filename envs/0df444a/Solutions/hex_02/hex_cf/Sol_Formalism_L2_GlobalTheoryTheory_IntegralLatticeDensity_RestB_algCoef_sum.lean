-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.algCoef_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:02:01.386406+00:00
-- url     : https://prove2.me/submissions/431639b0-a7f6-4094-af33-ac1c8121f1b4

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Theorems.hex_18.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_taylor_lin
import Theorems.hex_b2.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_isIntegral_of_mem_Qbar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
theorem _root_.solution {ι : Type*} [Fintype ι] (r : ι → ℂ) (hr : ∀ k, r k ∈ Qbar) (F : ι → VC D N N' → ℂ)
    (hF : ∀ k (m : ℕ), ContDiff ℂ m (F k)) (hA : ∀ k, AlgCoef D (F k)) :
    AlgCoef D (fun z => ∑ k, r k * F k z) := by
  choose M hM hC using hA
  let M' : ι → IntermediateField ℚ ℂ := fun k => M k ⊔ IntermediateField.adjoin ℚ {r k}
  haveI : ∀ k, FiniteDimensional ℚ (M k) := hM
  haveI : ∀ k, FiniteDimensional ℚ (IntermediateField.adjoin ℚ {r k}) := fun k =>
    IntermediateField.adjoin.finiteDimensional (isIntegral_of_mem_Qbar (hr k))
  haveI : ∀ k, FiniteDimensional ℚ (M' k) := fun k => IntermediateField.finiteDimensional_sup _ _
  refine ⟨⨆ k, M' k, IntermediateField.finiteDimensional_iSup_of_finite, fun α => ?_⟩
  rw [taylor_lin r F hF α]
  refine sum_mem fun k _ => mul_mem ?_ ?_
  · exact le_iSup M' k (le_sup_right (a := M k) (b := IntermediateField.adjoin ℚ {r k})
      (IntermediateField.subset_adjoin ℚ {r k} (Set.mem_singleton _)))
  · exact le_iSup M' k (le_sup_left (a := M k) (b := IntermediateField.adjoin ℚ {r k}) (hC k α))
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
