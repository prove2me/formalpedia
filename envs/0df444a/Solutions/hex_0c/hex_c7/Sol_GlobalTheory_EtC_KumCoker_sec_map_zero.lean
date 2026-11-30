-- Prove2me | solution 1 for GlobalTheory.EtC.KumCoker.sec_map_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:25.918813+00:00
-- url     : https://prove2.me/submissions/462a3fcd-5370-4ca1-965e-ab04bbad32e1

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerCokernelToMultiplicativeGroupBijective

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumCoker
namespace GlobalTheory.EtC.KumCoker
theorem _root_.solution {R : Type} [CommRing R] {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (0 : F ⟶ G) x = 0 := rfl
end GlobalTheory.EtC.KumCoker
