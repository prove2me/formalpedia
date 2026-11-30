-- Prove2me | Definitions.hex_ce.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:01:48.88321+00:00
-- url     : https://prove2.me/theorems/ce535f7c-d46e-5014-98f1-e763ab71a80b
-- title:
--   Restrict Scalars Resolution Map Augmentation Spec
-- statement:
--   Definitions and structural lemmas for Restrict Scalars Resolution Map Augmentation Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsResolutionMapAugmentationSpec.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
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
namespace GlobalTheory.EtC
section
variable {R S : Type} [CommRing R] [CommRing S]
def rcxSemi (φ : R →+* S) {K : Cx S} {J : Cx R} (m : (rcx φ).obj K ⟶ J) : SemiMap K J where
  app U s := ((m.f s).hom.app (op U)).hom.toAddMonoidHom
  nat g s a := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((m.f s).hom.naturality g.op)) a).symm
  comm U s t a := by
    have h := congrArg (fun k => ((k.hom.app (op U)).hom a)) (m.comm s t)
    refine Eq.trans ?_ (h.trans ?_) <;> rfl
end
end GlobalTheory.EtC


