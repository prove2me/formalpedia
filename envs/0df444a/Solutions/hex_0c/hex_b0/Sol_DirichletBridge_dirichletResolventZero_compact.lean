-- Prove2me | solution 1 for DirichletBridge.dirichletResolventZero_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:16.685861+00:00
-- url     : https://prove2.me/submissions/54ca724c-d0bb-4ac5-a3d2-05cb62ef9987

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_21.Thm_PolyaBridge_CoerciveForm_formInverse_compact
public import Theorems.hex_58.hex_53.Thm_DirichletBridge_inclusion_compact_of_bounded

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    IsCompactOperator (dirichletResolventZero Ω hbdd) :=
  PolyaBridge.CoerciveForm.formInverse_compact (inclusion Ω)
    (inclusion_compact_of_bounded Ω hopen hbdd) (energyForm Ω)
    (energyForm_coercive Ω hbdd)
end DirichletBridge
