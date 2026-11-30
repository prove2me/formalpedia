-- Prove2me | solution 1 for DirichletBridge.dirichletOperator_form_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:35.999124+00:00
-- url     : https://prove2.me/submissions/487bb347-36d5-46a2-a01e-f6342676970d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_d1.Thm_DirichletBridge_inclusion_injective
public import Theorems.hex_9b.hex_88.Thm_DirichletBridge_inclusion_dense
public import Theorems.hex_27.hex_73.Thm_PolyaBridge_CoerciveForm_form_representation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : H01 Ω) (f : DomainL2 Ω) :
    (∃ hu : inclusion Ω u ∈ (dirichletOperator Ω hbdd).domain,
      dirichletOperator Ω hbdd ⟨inclusion Ω u, hu⟩ = f) ↔
      ∀ v : H01 Ω, energyForm Ω u v = ⟪f, inclusion Ω v⟫_ℝ :=
  PolyaBridge.CoerciveForm.form_representation (inclusion Ω) (inclusion_dense Ω hopen)
    (inclusion_injective Ω hopen.measurableSet) (energyForm Ω) (energyForm_coercive Ω hbdd)
    u f
end DirichletBridge
