-- Prove2me | solution 2 for GlobalTheory.AutGrowth.KilledFin.fd_adjoin_of_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:02:43.055037+00:00
-- url     : https://prove2.me/submissions/c88ebe7a-d39d-4474-ab0b-12e16675498c

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEiStatement
import Definitions.hex_cb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalEigenIntertwinersStatement
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMapsStatement
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth GlobalTheory.AutGrowth.KilledFin
namespace GlobalTheory.AutGrowth.KilledFin
theorem _root_.solution (M : Type) [AddCommGroup M] [Module ℂ M] (A : Type) [Ring A] [Algebra ℂ A]
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ M) (ev : A →ₗ[ℂ] V)
    (hev : FiniteDimensional ℂ (LinearMap.range ev)) (hker : LinearMap.ker ev ≤ LinearMap.ker ρ.toLinearMap)
    (S : Set (Module.End ℂ M)) (hS : S ⊆ ρ.range) : FiniteDimensional ℂ (Algebra.adjoin ℂ S) := by
  haveI : FiniteDimensional ℂ (A ⧸ LinearMap.ker ev) :=
    LinearEquiv.finiteDimensional (ev.quotKerEquivRange).symm
  have hR : FiniteDimensional ℂ (LinearMap.range ρ.toLinearMap) := by
    rw [← Submodule.range_liftQ (LinearMap.ker ev) ρ.toLinearMap hker]
    infer_instance
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℂ S) ≤ LinearMap.range ρ.toLinearMap := by
    intro x hx
    obtain ⟨y, rfl⟩ := Algebra.adjoin_le hS hx
    exact ⟨y, rfl⟩
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.AutGrowth.KilledFin
