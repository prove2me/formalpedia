-- Prove2me | solution 3 for GroundTheory.Automorphic.HermitianForm.mem_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:58.577475+00:00
-- url     : https://prove2.me/submissions/c7cbfc5d-d604-4ddc-b5b9-682e9782efaf

import Mathlib
import Definitions.hex_2f.hex_b6.Def_GroundTheory_AutomorphicForms_QuadraticConj
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable (V : Type*) [AddCommGroup V] [Module E V]
variable {F E V}
open GroundTheory.Automorphic.HermitianForm
theorem solution {h : HermitianForm F E V} {g : V ≃ₗ[E] V} :
    g ∈ h.unitaryGroup ↔ ∀ x y, h.toSesq (g x) (g y) = h.toSesq x y := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold h.unitaryGroup; try unfold h.toSesq; first | tauto | simp_all | grind | aesop)
