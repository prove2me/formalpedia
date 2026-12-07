-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.isogOfHom_toHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:24.390586+00:00
-- url     : https://prove2.me/submissions/8db682cd-628e-4148-ab8d-78d071542028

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
theorem solution (Q : isogHom E E') (hQ : Q ≠ 0) : (isogOfHom Q hQ).toHom = Q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
