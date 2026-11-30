-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H__of_restrict_e5a01cb536c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:42:00.730483+00:00
-- url     : https://prove2.me/submissions/0381fc54-eea7-4a40-9996-ce7e6eb71bcf

import Mathlib
import Definitions.hex_2c.hex_e6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHOver
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_42.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SheafHEquiv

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
open CategoryTheory Limits Opposite Abelian TopologicalSpace AlgebraicGeometry
universe w' v u
noncomputable section
variable {X : Scheme.{u}} (U : X.Opens)
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf ((Opens.grothendieckTopology X.toTopCat).over U) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology U.toScheme.toTopCat) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) (n : ℕ)
    [h : Subsingleton (Sheaf.H.{w'} (modulesAb (F.restrict U.ι)) n)] :
    Subsingleton ((modulesAb F).H' n U) :=
  (cohomologyPresheafAddEquivRestrict.{w'} U F n).toEquiv.subsingleton
end GroundTheory.Arith.SchemeCoh
