-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.map_rs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:57:37.061731+00:00
-- url     : https://prove2.me/submissions/bc02794d-d188-4b7c-a3b2-d125cbed9523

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
theorem solution {F G : Shv R} (φ : F ⟶ G) {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) (x : Sec F W.toScheme) :
    Sec.map φ (rs h x) = rs h (Sec.map φ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
