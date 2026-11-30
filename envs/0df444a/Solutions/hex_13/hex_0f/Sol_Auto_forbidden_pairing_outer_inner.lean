-- Prove2me | solution 1 for Auto.forbidden_pairing_outer_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:22:04.203553+00:00
-- url     : https://prove2.me/submissions/9681ddbf-2bdb-4af8-8075-9d302d7e9290

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_bb.hex_41.Thm_Auto_det3_add_left
public import Theorems.hex_46.hex_52.Thm_Auto_det3_cycle
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {ξ₁ ξ₂ ξ₃ ξ₄ : EuclideanSpace ℝ (Fin 3)}
    (h₁ : 0 < det3 ξ₁ ξ₂ ξ₃) (h₄ : 0 < det3 ξ₂ ξ₃ ξ₄) :
    ξ₁ + ξ₄ ≠ ξ₂ + ξ₃ := by
  intro hcon
  have h := congrArg (fun v ↦ det3 v ξ₂ ξ₃) hcon
  simp only [det3_add_left, det3_self_fst_snd, det3_self_fst_trd, add_zero] at h
  rw [det3_cycle ξ₂ ξ₃ ξ₄] at h
  linarith
end Auto
