-- Prove2me | solution 1 for DirichletBridge.complexFormSolution_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:57.708412+00:00
-- url     : https://prove2.me/submissions/79e14ccc-f505-43f6-9c3b-76460d2792c9

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4c.hex_54.Thm_PolyaBridge_CoerciveForm_solution_form
public import Theorems.hex_b2.hex_87.Thm_DirichletBridge_complex_form_equation_iff_real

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (f : ComplexDomainL2 Ω) (v : ComplexH01 Ω) :
    complexEnergyForm Ω (complexFormSolution Ω hbdd f) v =
      ⟪f, complexInclusion Ω v⟫_ℂ := by
  have hs : ∀ w : ComplexH01 Ω,
      complexEnergyForm Ω (complexFormSolution Ω hbdd f) w =
        ⟪f, complexInclusion Ω w⟫_ℂ :=
    (complex_form_equation_iff_real Ω hΩ _ f).mpr (by
      constructor
      · intro w
        simp only [complexFormSolution, realH01Part_assemble]
        exact PolyaBridge.CoerciveForm.solution_form _ _ _ _ _
      · intro w
        simp only [complexFormSolution, imagH01Part_assemble]
        exact PolyaBridge.CoerciveForm.solution_form _ _ _ _ _)
  exact hs v
end DirichletBridge
