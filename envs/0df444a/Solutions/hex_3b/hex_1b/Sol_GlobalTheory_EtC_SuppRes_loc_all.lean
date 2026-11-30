-- Prove2me | solution 1 for GlobalTheory.EtC.SuppRes.loc_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:53.091652+00:00
-- url     : https://prove2.me/submissions/fb153069-4c3f-4c43-b261-bc618f1fac19

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Definitions.hex_e6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexQuasiIsoIffSections
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_ac.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedSectionsTateTwistResolution
import Theorems.hex_30.hex_a2.Thm_GlobalTheory_T_etaleLocal_property_calculus_rules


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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppRes
open ClsSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.SuppRes
theorem _root_.solution {U : Scheme.{0}} {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P :=
  GlobalTheory.T.etaleLocal_property_calculus_rules.1 U P h
end GlobalTheory.EtC.SuppRes
