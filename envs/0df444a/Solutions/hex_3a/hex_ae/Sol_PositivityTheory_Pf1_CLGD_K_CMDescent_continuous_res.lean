-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.continuous_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:23:19.840974+00:00
-- url     : https://prove2.me/submissions/7e6c5505-ee9f-4131-a121-70650f7f6ebd

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_38.hex_b6.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_exists_finiteDimensional_res_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
theorem solution [FiniteDimensional F E] (hint : ∀ x : Ω, IsIntegral F x → IsIntegral E x) :
    Continuous (res F (E := E) (Ω := Ω)) := by
  refine continuous_of_continuousAt_one (res F) ?_
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨M, hM, hMs⟩ := hs
  obtain ⟨M', hM', hM'le⟩ := exists_finiteDimensional_res_le F M hint
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  exact ⟨M', hM', fun σ hσ ↦ hMs (hM'le σ hσ)⟩
