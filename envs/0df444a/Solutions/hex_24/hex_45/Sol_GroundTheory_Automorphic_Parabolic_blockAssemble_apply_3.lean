-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.blockAssemble_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:53:04.375342+00:00
-- url     : https://prove2.me/submissions/efeb2337-a7fe-438b-801d-8b455594195e

import Mathlib
import Definitions.hex_39.hex_28.Def_GroundTheory_AutomorphicForms_AdmissibleInduction
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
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
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
variable {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable (R : Type*) [CommRing R]
variable {β R}
theorem solution (X : ∀ a : Set.range β, Matrix (Fiber β a) (Fiber β a) R)
    (i j : Fin n) :
    blockAssemble β R X i j = blockDiagonal' X ((Equiv.sigmaFiberEquiv (blockOf β)).symm i)
      ((Equiv.sigmaFiberEquiv (blockOf β)).symm j) := by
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
  | (try unfold blockAssemble; try unfold blockDiagonal; try unfold Equiv.sigmaFiberEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
