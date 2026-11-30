-- Prove2me | solution 1 for Auto.norm_eZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:57:01.545419+00:00
-- url     : https://prove2.me/submissions/c44b45b4-9671-4b09-aec7-8c722df853a6

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_60.hex_43.Thm_Auto_norm_e

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (k : ℤ) (θ : ℝ) : ‖eZ k θ‖ = 1 := norm_e _
end Auto
