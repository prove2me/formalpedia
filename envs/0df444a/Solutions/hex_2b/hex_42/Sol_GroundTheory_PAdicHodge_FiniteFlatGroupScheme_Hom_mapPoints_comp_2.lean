-- Prove2me | solution 2 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:19.616521+00:00
-- url     : https://prove2.me/submissions/b5bd324c-66ad-4ee1-8485-d7ed002532d0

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
theorem solution {G G' G'' : FiniteFlatGroupScheme.{u, v} R} (f : G ⟶ G')
    (g : G' ⟶ G'') : (f ≫ g).mapPoints A = (g.mapPoints A).comp (f.mapPoints A) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
