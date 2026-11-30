-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.apply_vector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:44:04.380512+00:00
-- url     : https://prove2.me/submissions/3a3fa31e-bfbd-46ea-a225-2d24a826a578

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_73.hex_67.Thm_PolyaBridge_ComplexInverseOperator_partial_ker_eq_bot
attribute [local simp] PolyaBridge.ComplexInverseOperator.domainVector_coe

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (f : H) : operator K (domainVector K f) = f := by
  change (K.toLinearMap.toPMap ⊤).inverse ⟨K f, _⟩ = (f : H)
  simpa using (LinearPMap.inverse_apply_eq (f := K.toLinearMap.toPMap ⊤)
    (partial_ker_eq_bot K hKinj) (x := ⟨f, Submodule.mem_top⟩) rfl)
end PolyaBridge.ComplexInverseOperator
