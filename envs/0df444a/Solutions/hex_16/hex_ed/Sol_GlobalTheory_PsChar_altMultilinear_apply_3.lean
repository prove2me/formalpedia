-- Prove2me | solution 3 for GlobalTheory.PsChar.altMultilinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:58.802754+00:00
-- url     : https://prove2.me/submissions/887823ce-0929-4c40-8f9b-56829c5f6702

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_99.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
variable {R A : Type*} [CommRing A] [Ring R] [Algebra A R]
theorem solution (T : R →ₗ[A] A) (n : ℕ) (x : Fin n → R) :
    altMultilinear T n x = alt (fun r => T r) n x := by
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
  | (try unfold altMultilinear; try unfold alt; first | rfl | simp_all | ring | omega | grind | aesop)
