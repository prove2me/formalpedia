-- Prove2me | solution 1 for GlobalTheory.EtC.SuppAcyc.map_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:31:20.878956+00:00
-- url     : https://prove2.me/submissions/ee59e4b1-5b21-4a9f-a02f-d5358ae0a3b1

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Definitions.hex_08.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNatural
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppo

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppAcyc
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.SuppAcyc
theorem _root_.solution {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (a : Sec F U) :
    Sec.map (φ ≫ ψ) a = Sec.map ψ (Sec.map φ a) := rfl
end GlobalTheory.EtC.SuppAcyc
