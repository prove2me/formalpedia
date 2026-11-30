-- Prove2me | solution 1 for DirichletBridge.coreToH01_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:21.172265+00:00
-- url     : https://prove2.me/submissions/b10d737d-247e-4319-aaa6-4bafd5764e5d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_64.hex_12.Thm_DirichletBridge_coreValue_eq_zero_imp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) : Function.Injective (coreToH01 Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply Subtype.ext
  apply coreValue_eq_zero_imp Ω u
  have h := congrArg (value Ω) hu
  simpa using h
end DirichletBridge
