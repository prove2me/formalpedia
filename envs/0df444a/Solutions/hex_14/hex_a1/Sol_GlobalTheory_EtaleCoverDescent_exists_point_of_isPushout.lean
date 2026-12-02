-- Prove2me | solution 1 for GlobalTheory.EtaleCoverDescent.exists_point_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:26:25.817891+00:00
-- url     : https://prove2.me/submissions/c7c210ce-c16a-4f1d-9c38-ab123dc939bd

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
import Definitions.hex_21.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoverModelOfIsColimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtaleCoverDescent
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct
namespace GlobalTheory.EtaleCoverDescent
namespace _root_.GlobalTheory.EtaleCoverDescent
theorem _root_.solution {R S T P : CommRingCat.{0}} {f : R ⟶ S} {g : R ⟶ T}
    {inl : S ⟶ P} {inr : T ⟶ P} (H : IsPushout f g inl inr) (x : Spec S) (y : Spec T)
    (hxy : Spec.map f x = Spec.map g y) : ∃ z : Spec P, Spec.map inl z = x := by
  have hP := isPullback_SpecMap_of_isPushout f g inl inr H
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨hP.isoPullback.inv w, ?_⟩
  rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst]
  exact hw
end _root_.GlobalTheory.EtaleCoverDescent
end GlobalTheory.EtaleCoverDescent
