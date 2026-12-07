-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.rs_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:11:04.78177+00:00
-- url     : https://prove2.me/submissions/ac77d5f5-b185-4248-957b-781cb6407eb8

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
theorem solution {G : Shv R} {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) (x y : Sec G W.toScheme) :
    rs h (x - y) = rs h x - rs h y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
