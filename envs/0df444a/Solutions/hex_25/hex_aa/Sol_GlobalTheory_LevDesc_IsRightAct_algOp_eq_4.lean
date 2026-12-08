-- Prove2me | solution 4 for GlobalTheory.LevDesc.IsRightAct.algOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:40:52.467972+00:00
-- url     : https://prove2.me/submissions/af4cb1f3-8053-4aba-be2c-cdbd8ad1303d

import Mathlib
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRightActFunPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevDesc
variable {G K R : Type} [Group G] [Field K] [CommRing R] [Algebra K R]
variable (st : G → R →ₐ[K] R)
theorem solution {st : G → R →ₐ[K] R} (hs : IsRightAct st) (e : MonoidAlgebra K G) :
    algOp st e = hs.leftRep.asAlgebraHom e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold algOp; try unfold hs.leftRep.asAlgebraHom; first | rfl | ring | abel | norm_num | simp_all | grind)
