-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_closure_image_coreLattice_b18987363aa7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:34.976676+00:00
-- url     : https://prove2.me/submissions/3ce1b995-0e51-4391-8286-ec93d189c5d4

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_70.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_transCore_430b58f6c276
import Theorems.hex_a5.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isClosed_transCore_86b55b5e6db6
import Theorems.hex_53.hex_23.Thm_GroundTheory_Automorphic_denseRange_toFinAdele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution (g : unitaryPoints K E H (FinAdele K)) :
    closure (toFinAdele K E ι '' (coreLattice b H g : Set (ι → K ⊗[K] E))) = transCore b H g := by
  have himage : toFinAdele K E ι '' (coreLattice b H g : Set (ι → K ⊗[K] E)) =
      transCore b H g ∩ Set.range (toFinAdele K E ι) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x, rfl⟩
    · rintro ⟨hz, x, rfl⟩
      exact ⟨x, hz, rfl⟩
  apply le_antisymm
  · exact closure_minimal (by rw [himage]; exact Set.inter_subset_left) (isClosed_transCore b g)
  · rw [himage]
    exact denseRange_toFinAdele.open_subset_closure_inter (isOpen_transCore b g)
end GroundTheory.Heights₂.Heights.FiniteCovolume
