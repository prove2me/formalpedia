-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_isCompact_normOneUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:59.051279+00:00
-- url     : https://prove2.me/submissions/7af5bdda-1b6e-4dc3-a2a7-0ce629292a49

import Mathlib
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
import Definitions.hex_41.hex_65.Def_GroundTheory_AutomorphicForms_AnisotropicDivisionCompact
import Theorems.hex_52.hex_ac.Thm_P2M_GroundTheory_Automorphic_Anisotropic_rationalUnits__eq_1bca5a93e49f
import Theorems.hex_64.hex_f3.Thm_GroundTheory_Automorphic_Anisotropic_isCompact_preimage_rmatUnits
import Theorems.hex_21.hex_e4.Thm_GroundTheory_Automorphic_Anisotropic_exists_isCompact_rmatUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable (K : Type*) [Field K] [NumberField K] (D : Type*) [DivisionRing D] [Algebra K D]
attribute [local instance] adeleTensorTopology
attribute [local instance] isModuleTopology_adeleTensor
attribute [local instance] isTopologicalRing_adeleTensor
variable {K D}
variable [FiniteDimensional K D] {d : ℕ} (b : Basis (Fin d) K D)
attribute [local instance] t2Space_adeleTensor
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution :
    ∃ Ω : Set (𝔸[K] ⊗[K] D)ˣ, IsCompact Ω ∧ ∀ x ∈ normOneUnits b,
      ∃ δ : Dˣ, (rationalUnits K D δ)⁻¹ * x ∈ Ω := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_rmatUnits b
  refine ⟨rmatUnits b 𝔸[K] ⁻¹' C, isCompact_preimage_rmatUnits b hC, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ := h x hx
  exact ⟨_, by rw [← rationalUnits'_eq]; exact hξ⟩
end GroundTheory.Automorphic.Anisotropic
