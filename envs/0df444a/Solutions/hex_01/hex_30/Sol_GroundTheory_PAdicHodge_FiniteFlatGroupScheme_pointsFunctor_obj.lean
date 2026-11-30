-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:21.153194+00:00
-- url     : https://prove2.me/submissions/7dfef7e4-e914-4b37-aef4-bc23c913b65e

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
theorem _root_.solution (A : CommAlgCat.{w} R) :
    G.pointsFunctor.obj A = CommGrpCat.of (G.Points A) := rfl
end GroundTheory.PAdicHodge.FiniteFlatGroupScheme
