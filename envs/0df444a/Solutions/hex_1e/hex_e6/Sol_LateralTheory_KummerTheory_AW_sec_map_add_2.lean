-- Prove2me | solution 2 for LateralTheory.KummerTheory.AW.sec_map_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:32:13.311592+00:00
-- url     : https://prove2.me/submissions/81cc5972-856a-4231-8d77-8dc8ffbf207a

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
theorem solution {F G : Shv R} (φ ψ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ + ψ) x = Sec.map φ x + Sec.map ψ x := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
