-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Bd.sec_map_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:38:25.748639+00:00
-- url     : https://prove2.me/submissions/9ba96c69-3a5a-4b46-a621-afab6fd5ae02

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_c1.hex_14.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgHomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
theorem solution {R : Type} [CommRing R] {F G : Shv R} (a : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map a x) = Sec.map a (Sec.res g x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
