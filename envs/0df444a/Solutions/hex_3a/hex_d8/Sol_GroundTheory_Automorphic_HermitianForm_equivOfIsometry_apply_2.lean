-- Prove2me | solution 2 for GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:54.237959+00:00
-- url     : https://prove2.me/submissions/8f2430f5-b2bd-408d-b958-f22d373fba0d

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_b1.hex_51.Def_GroundTheory_AutomorphicForms_HermitianWitt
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
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂]
open GroundTheory.Automorphic.HermitianForm
theorem solution [FiniteDimensional E V] (h : HermitianForm F E V) (f : V →ₗ[E] V)
    (hf : ∀ x y, h.toSesq (f x) (f y) = h.toSesq x y) (x : V) :
    h.equivOfIsometry f hf x = f x := by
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
  | (try unfold h.equivOfIsometry; first | rfl | simp_all | ring | omega | grind | aesop)
