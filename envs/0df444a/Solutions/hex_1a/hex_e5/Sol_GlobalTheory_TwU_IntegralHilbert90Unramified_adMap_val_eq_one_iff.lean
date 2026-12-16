-- Prove2me | solution 1 for GlobalTheory.TwU.IntegralHilbert90Unramified.adMap_val_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:26:03.832176+00:00
-- url     : https://prove2.me/submissions/6f894d2a-8f7b-4bd5-b47c-71a73e3108b8

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_db.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEq
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralHilbert90DetHostField
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_locMap_val_eq_one_iff
import Theorems.hex_07.hex_92.Thm_GlobalTheory_AdeleBaseChange_adMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.IntegralHilbert90Unramified
open GlobalTheory.AdeleBaseChange GlobalTheory.TwU.IntegralHilbert90
namespace GlobalTheory.TwU.IntegralHilbert90Unramified
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (n : FiniteAdeleRing (𝓞 F) F) (P : HeightOneSpectrum (𝓞 E)) :
    Valued.v (adMap F E n P) = 1 ↔ Valued.v (n (P.under (𝓞 F))) = 1 := by
  rw [adMap_apply]
  exact locMap_val_eq_one_iff P _
end GlobalTheory.TwU.IntegralHilbert90Unramified
