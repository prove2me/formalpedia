-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_preimage_mulRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:52.096223+00:00
-- url     : https://prove2.me/submissions/4ae2c075-3dc9-47ed-853d-e929b0adc9c9

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (μ : Measure G) (g : G) :
    IsFundamentalDomain Γ ((· * g) ⁻¹' fundamentalDomain Γ) μ := by
  refine IsFundamentalDomain.mk'
    ((measurableSet_fundamentalDomain Γ).preimage (measurable_mul_const g)).nullMeasurableSet
    fun x => ?_
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_smul_mem_fundamentalDomain Γ (x * g)
  refine ⟨γ, ?_, fun δ hδ => huniq δ ?_⟩
  · change γ • x * g ∈ fundamentalDomain Γ
    rwa [Subgroup.smul_def, smul_eq_mul, mul_assoc]
  · change δ • x * g ∈ fundamentalDomain Γ at hδ
    rwa [Subgroup.smul_def, smul_eq_mul, mul_assoc] at hδ
end GroundTheory.Automorphic.RightCosetSpace
