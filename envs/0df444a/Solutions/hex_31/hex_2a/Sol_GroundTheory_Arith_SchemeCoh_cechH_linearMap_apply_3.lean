-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.cechH.linearMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:52.286121+00:00
-- url     : https://prove2.me/submissions/5ab85fa4-df5d-4860-ba89-6194953f0665

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_5a.hex_ab.Thm_GroundTheory_Arith_SchemeCoh_H_linearMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable {X : Scheme.{u}} {ι : Type w} (U : ι → X.Opens) (A : Type*) [CommRing A]
  [Algebra A Γ(X, ⊤)]
theorem solution {F G : X.Modules} (φ : F ⟶ G) (n : ℕ)
    (x : cechH (modulesAb F).obj U n) :
    cechH.linearMap U A φ n x = cechHMap U (modulesAbMap φ).hom n x := by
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
  | (try unfold cechH.linearMap; try unfold cechHMap; try unfold modulesAbMap; first | rfl | simp_all | ring | omega | grind | aesop)
