-- Prove2me | solution 1 for GlobalTheory.EtC.InjFlat.sec_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:42.626134+00:00
-- url     : https://prove2.me/submissions/4b9d6456-b3a3-44e6-b891-69b525c7ba3d

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqZeroOfSmulEqZero
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheaf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjFlat
namespace GlobalTheory.EtC.InjFlat
theorem _root_.solution (S : Type) [CommRing S] (M : Shv S) [Injective M] (U : Scheme.{0}) :
    Injective (M.obj.obj (op U)) := by
  have h1 : Injective M.obj :=
    (sheafificationAdjunction Scheme.etaleTopology (ModuleCat.{1} (ULift.{1} S))).map_injective M inferInstance
  exact (evaluationAdjunctionRight (ModuleCat.{1} (ULift.{1} S)) (op U)).map_injective M.obj h1
end GlobalTheory.EtC.InjFlat
