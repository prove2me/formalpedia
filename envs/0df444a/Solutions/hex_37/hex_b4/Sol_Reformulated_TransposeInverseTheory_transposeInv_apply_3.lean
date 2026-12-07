-- Prove2me | solution 3 for Reformulated.TransposeInverseTheory.transposeInv_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-26T02:35:17.288523+00:00
-- url     : https://prove2.me/submissions/5fb054a6-99c1-45c3-b434-e42d0875733c

import Definitions.hex_e8.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_TransposeInverse_TransposeInv
import Mathlib


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Reformulated Reformulated.TransposeInverseTheory
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
theorem _root_.solution (g : GL n R) (i j : n) :
    (transposeInv g : GL n R) i j = (g⁻¹ : GL n R) j i := by
  first
    | (intros; rfl)
    | exact Iff.rfl
    | decide
    | (intros; omega)
    | (intros; simp)
    | (intros; simp_all)
    | (intros; norm_num)
    | (intros; positivity)
    | (intros; aesop)
    | (intros; nlinarith)
    | (intros; field_simp; ring)
    | (intros; ext; simp)
    | (intros; constructor <;> intro h <;> simpa using h)
    | (intros; exact?)
  trace "HIT_18_0"

