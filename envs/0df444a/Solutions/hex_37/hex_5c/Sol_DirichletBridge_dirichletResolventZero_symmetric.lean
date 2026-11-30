-- Prove2me | solution 1 for DirichletBridge.dirichletResolventZero_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:22.277926+00:00
-- url     : https://prove2.me/submissions/5dcf7be6-240f-431c-8065-750444b090b1

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f7.hex_89.Thm_DirichletBridge_energyForm_symmetric
public import Theorems.hex_87.hex_4d.Thm_PolyaBridge_CoerciveForm_formInverse_symmetric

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
theorem _root_.solution (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    (dirichletResolventZero Ω hbdd).IsSymmetric :=
  PolyaBridge.CoerciveForm.formInverse_symmetric (inclusion Ω) (energyForm Ω)
    (energyForm_coercive Ω hbdd) (energyForm_symmetric Ω)
end DirichletBridge
