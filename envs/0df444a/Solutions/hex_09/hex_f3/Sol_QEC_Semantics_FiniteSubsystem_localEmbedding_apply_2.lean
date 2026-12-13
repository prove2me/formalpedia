-- Prove2me | solution 2 for QEC.Semantics.FiniteSubsystem.localEmbedding_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.568573+00:00
-- url     : https://prove2.me/submissions/10476f3c-04a0-45e6-ab8f-b955b6439cde

import Mathlib
import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u
open QEC.Semantics.FiniteSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (S : FiniteSubsystem ι) (h : S.selectedSystem) :
    S.localEmbedding h = h ⊗ₜ[Complex] S.complementAnchor := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold S.localEmbedding; try unfold S.complementAnchor; first | rfl | simp_all | ring | omega | grind | aesop)
