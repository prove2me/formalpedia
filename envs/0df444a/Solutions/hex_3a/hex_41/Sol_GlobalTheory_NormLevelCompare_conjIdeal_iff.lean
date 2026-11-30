-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.conjIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:01.112151+00:00
-- url     : https://prove2.me/submissions/b4adf92f-78af-4b5d-a12b-b1b1f4874a88

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_5d.hex_ab.Thm_GlobalTheory_NormLevelCompare_conj_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) {c : K ≃ₐ[ℚ] K} (hc : c δ = -δ)
    (𝔐 𝔐' : Ideal (𝓞 K)) :
    (∀ x : 𝓞 K, x ∈ 𝔐' ↔ ∃ y ∈ 𝔐, algebraMap (𝓞 K) E x =
      IsCMField.complexConj E (algebraMap (𝓞 K) E y)) ↔ 𝔐' = IndefiniteRowSideFullHecke.IdeleNormTraceForm.conjIdeal c 𝔐 := by
  have hs : Function.Surjective (RingOfIntegers.mapRingHom (c : K →+* K)) := fun x =>
    ⟨RingOfIntegers.mapRingHom (c.symm : K →+* K) x, RingOfIntegers.ext (c.apply_symm_apply _)⟩
  rw [SetLike.ext_iff]
  refine forall_congr' fun x => iff_congr Iff.rfl ?_
  unfold IndefiniteRowSideFullHecke.IdeleNormTraceForm.conjIdeal
  rw [Ideal.mem_map_iff_of_surjective _ hs]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K E, IsScalarTower.algebraMap_apply (𝓞 K) K E,
    conj_algebraMap hK hc, (algebraMap K E).injective.eq_iff]
  exact ⟨fun h => RingOfIntegers.ext h.symm, fun h => h ▸ rfl⟩
end GlobalTheory.NormLevelCompare
