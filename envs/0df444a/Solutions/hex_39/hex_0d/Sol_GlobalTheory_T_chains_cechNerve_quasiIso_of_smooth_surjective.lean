-- Prove2me | solution 1 for GlobalTheory.T.chains_cechNerve_quasiIso_of_smooth_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:58:22.820124+00:00
-- url     : https://prove2.me/submissions/7e5b6c81-7f4a-456b-8fab-1eb9cddf69f9

import Mathlib
import Definitions.hex_14.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjectiveStatement
import Theorems.hex_a3.hex_ad.Thm_GlobalTheory_EtC_chains_cechAug_quasiIso_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) [Smooth f] [Surjective f], QuasiIso ((chains R).map (cechAug f)) := by
  first | exact @GlobalTheory.EtC.chains_cechAug_quasiIso_of_smooth | exact GlobalTheory.EtC.chains_cechAug_quasiIso_of_smooth | (intros; apply GlobalTheory.EtC.chains_cechAug_quasiIso_of_smooth <;> assumption)
end _root_.GlobalTheory.T
