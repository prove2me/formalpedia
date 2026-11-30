-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:31.575692+00:00
-- url     : https://prove2.me/submissions/497f3f7e-b85b-4c74-b469-7f2a77745735

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution {G : Shv R} {A B : Scheme.{0}} (f : A ⟶ B) (x y : Sec G B) :
    Sec.res f (x - y) = Sec.res f x - Sec.res f y := map_sub (G.obj.map f.op).hom x y
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
