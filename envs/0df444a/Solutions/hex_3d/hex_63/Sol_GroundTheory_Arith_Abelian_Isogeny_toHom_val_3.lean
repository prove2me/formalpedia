-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.Isogeny.toHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:36.694098+00:00
-- url     : https://prove2.me/submissions/c8eb34a7-45ee-423f-9961-25a0bcec0f38

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
theorem solution (φ : Isogeny E E') : φ.toHom.1 = φ.1 := by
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
  | (try unfold toHom; first | rfl | simp_all | ring | omega | grind | aesop)
