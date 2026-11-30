-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.points_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:47.223551+00:00
-- url     : https://prove2.me/submissions/3b45e958-22a3-4fb5-b4bc-3e497e5d127f

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
variable (G : FiniteFlatGroupScheme.{u, v} R)
variable {A : Type w} {B : Type w'} {C : Type*} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]
namespace GroundTheory.PAdicHodge.FiniteFlatGroupScheme
theorem _root_.solution (x y : G.Points A) (h : G.H) :
    (x * y) h = lmul' R (Algebra.TensorProduct.map x.ofConv y.ofConv (comul h)) := rfl
end GroundTheory.PAdicHodge.FiniteFlatGroupScheme
