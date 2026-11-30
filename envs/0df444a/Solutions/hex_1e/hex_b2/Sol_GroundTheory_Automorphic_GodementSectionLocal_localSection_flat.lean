-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.localSection_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:59:05.05618+00:00
-- url     : https://prove2.me/submissions/bd7fe80d-7c44-4b70-9758-d54d22a6fb56

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_a3.hex_af.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_eq_of_support_subset_shell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped NNReal ValuativeRel
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementSectionLocal
theorem _root_.solution (χ₁ χ₂ : Fˣ →* ℂˣ) (s s' : ℂ) {Ψ : (Fin 2 → F) → ℂ}
    (hΨ : Function.support Ψ ⊆ shell F) {k : GL (Fin 2) F} (hk : k ∈ GLnLocal.integralGL F 2) :
    localSection χ₁ χ₂ s Ψ k = localSection χ₁ χ₂ s' Ψ k := by
  rw [localSection_eq_of_support_subset_shell χ₁ χ₂ s hΨ hk,
    localSection_eq_of_support_subset_shell χ₁ χ₂ s' hΨ hk]
end GroundTheory.Automorphic.GodementSectionLocal
