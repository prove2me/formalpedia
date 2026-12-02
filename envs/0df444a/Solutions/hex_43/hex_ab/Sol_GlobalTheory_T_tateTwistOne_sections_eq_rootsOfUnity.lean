-- Prove2me | solution 1 for GlobalTheory.T.tateTwistOne_sections_eq_rootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:30:09.992465+00:00
-- url     : https://prove2.me/submissions/c197cf1f-d7ee-4086-bd13-cf3f5cfd5e0e

import Mathlib
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneSectionsEqRootsOfUnity
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ae.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneSectionsEqRootsOfUnityStatement
import Theorems.hex_54.hex_58.Thm_GlobalTheory_EtC_tw_one_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q], ∃ e : ∀ (C : Type) [CommRing C], IsUnit (q : C) → (onRings (tw q 1)).obj (CommRingCat.of C) ≃+ Additive (rootsOfUnity q C), ∀ (C D : Type) [CommRing C] [CommRing D] (φ : C →+* D) (hC : IsUnit (q : C)) (hD : IsUnit (q : D)) (x : (onRings (tw q 1)).obj (CommRingCat.of C)), ((Additive.toMul (e D hD (((onRings (tw q 1)).map (CommRingCat.ofHom φ)).hom x)) : rootsOfUnity q D) : Dˣ) = Units.map φ.toMonoidHom ((Additive.toMul (e C hC x) : rootsOfUnity q C) : Cˣ) := by
  first | (exact @GlobalTheory.EtC.tw_one_mu) | (exact GlobalTheory.EtC.tw_one_mu) | (intros; apply GlobalTheory.EtC.tw_one_mu  <;> assumption)
end _root_.GlobalTheory.T
