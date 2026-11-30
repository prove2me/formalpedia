-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.congr_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:35.420402+00:00
-- url     : https://prove2.me/submissions/163cfce2-4eb1-4bc9-8ba2-97f8882d7eeb

import Mathlib
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {C D C' D' C'' D'' : WeierstrassCurve F'} [C.IsElliptic] [D.IsElliptic] [C'.IsElliptic]
  [D'.IsElliptic] [C''.IsElliptic] [D''.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (hC : C = D) (hC' : C' = D') (φ : Isogeny C C') :
    (φ.congr hC hC').y = ffCongr hC φ.y := by
  subst hC hC'; rfl
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
