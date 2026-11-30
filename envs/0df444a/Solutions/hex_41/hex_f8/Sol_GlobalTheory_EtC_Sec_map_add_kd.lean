-- Prove2me | solution 1 for GlobalTheory.EtC.Sec.map_add_kd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T01:28:06.282066+00:00
-- url     : https://prove2.me/submissions/b699114b-9e23-4cab-82ba-947be838415b

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_f1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfUnityEtaleLocallyPowPrimitiveRootStatement
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSplittingDifferenceMulRootOfUnity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
namespace Sec
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := map_add _ x y
end Sec
end GlobalTheory.EtC
