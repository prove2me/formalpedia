-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.univ
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:53:15.204369+00:00
-- url     : https://prove2.me/submissions/a088cb56-fd47-470f-a844-51ad4f2d8cd4

import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.Scheme GroundTheory.Arith.SchemeCoh.Scheme.Modules GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
theorem _root_.solution (F : X.Modules) : Scheme.Modules.SupportedIn F Set.univ  := by
  intro U hU s
  have hU' : U = ⊥ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact (Set.disjoint_left.mp hU hx) (Set.mem_univ x)
  subst hU'
  have hT := TopCat.Sheaf.isTerminalOfEmpty (X := X.toTopCat) (C := AddCommGrpCat) ⟨F.val.presheaf, F.isSheaf⟩
  have hs := AddCommGrpCat.subsingleton_of_isZero hT.isZero
  exact @Subsingleton.elim _ hs _ _

