-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.mem_UWset_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:46:36.907916+00:00
-- url     : https://prove2.me/submissions/9b16671f-b163-4b75-9830-00bb59843364

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Theorems.hex_3d.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mul_mem_UH__9afb48dfb313

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {a b : Mat k r}
    (ha : a ∈ Formalism.QuantumDeterminants.UWset k r z) (hb : b ∈ Formalism.QuantumDeterminants.UWset k r z) : a * b ∈ Formalism.QuantumDeterminants.UWset k r z := by
  obtain ⟨haH, haE, haZ⟩ := ha
  obtain ⟨hbH, hbE, hbZ⟩ := hb
  refine ⟨mul_mem_UH' haH hbH, fun c => ⟨?_, ?_⟩, ?_⟩
  · rw [← Matrix.mulVec_mulVec, (hbE c).1, (haE c).1]
  · rw [← Matrix.mulVec_mulVec, (hbE c).2, (haE c).2]
  · rw [← Matrix.mulVec_mulVec, hbZ, haZ]
end ReciprocityTheory.ChartRestriction.DS.Lap
