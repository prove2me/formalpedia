-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.link_conjugate_curves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:15.025486+00:00
-- url     : https://prove2.me/submissions/d9457467-3698-40a0-bda9-f2ba96c07c30

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Theorems.hex_65.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_conjugate_torsion_point_exists
import Theorems.hex_12.hex_52.Thm_Formalism_MainNotions_StandardLatticesGL3_admissible_self_dual_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
open Formalism.L2.Th1 (F2.IsLat F2.HasCM)
variable [Fact _root_.Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.CMConjSetF]
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
theorem _root_.solution : LinkConjE := by
  intro D hn cc hcc δ hδ B χ ht N N' L₁ L₁' L₂ L₂' a₁ a₂ M _ hD c₁ c₂ ρ
  have : NumberField M := NumberField.mk
  obtain ⟨t0', ht0'⟩ := conjugate_torsion_point_exists D cc hcc δ hδ M hD ρ
  have hc : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  rw [(hn cc δ hc _ B.t0 N N' L₁ L₁' (StandardLatticesGL3.admissible_self_dual_even a₁).1 (StandardLatticesGL3.admissible_self_dual_even a₁).2.1 (StandardLatticesGL3.admissible_self_dual_even a₁).2.2 _
      (ht _ B.t0 N N' L₁ L₁' a₁) M ρ hD c₁ t0' ht0').1,
    (hn cc δ hc _ B.t0 N N' L₂ L₂' (StandardLatticesGL3.admissible_self_dual_even a₂).1 (StandardLatticesGL3.admissible_self_dual_even a₂).2.1 (StandardLatticesGL3.admissible_self_dual_even a₂).2.2 _
      (ht _ B.t0 N N' L₂ L₂' a₂) M ρ hD c₂ t0' ht0').1]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
