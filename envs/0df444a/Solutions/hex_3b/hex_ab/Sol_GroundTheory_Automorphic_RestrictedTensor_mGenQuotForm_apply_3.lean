-- Prove2me | solution 3 for GroundTheory.Automorphic.RestrictedTensor.mGenQuotForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:46.048403+00:00
-- url     : https://prove2.me/submissions/909fbe8d-82dd-4995-91ce-c175fc9b5610

import Mathlib
import Definitions.hex_f4.hex_c5.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Operators
import Definitions.hex_76.hex_db.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GenWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Module Set
variable {M : Type*} [Monoid M] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]
variable (ρ : Representation ℂ M V)
variable (e : End ℂ V) (N : Submodule ℂ V)
variable {ρ e N}
theorem solution (l : Dual ℂ V) (g : M) (n : N) :
    mGenQuotForm ρ e N l (mGenQuotRep ρ e N g (mGenQuotMk ρ e N n)) = l (e (ρ g n)) := by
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
  | (try unfold mGenQuotForm; try unfold mGenQuotRep; try unfold mGenQuotMk; first | rfl | simp_all | ring | omega | grind | aesop)
