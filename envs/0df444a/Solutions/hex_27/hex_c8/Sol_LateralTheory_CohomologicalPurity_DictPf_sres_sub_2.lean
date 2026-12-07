-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.DictPf.sres_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:59.764922+00:00
-- url     : https://prove2.me/submissions/093a1105-182f-4aa1-8142-27ac97b1b2e7

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
theorem solution {R : Type} [CommRing R] {G : Shv R} {X Y : Scheme.{0}} (f : Y ⟶ X) (a b : Sec G X) :
    Sec.res f (a - b) = Sec.res f a - Sec.res f b := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
