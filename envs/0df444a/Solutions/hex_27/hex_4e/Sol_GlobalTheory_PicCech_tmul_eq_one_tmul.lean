-- Prove2me | solution 1 for GlobalTheory.PicCech.tmul_eq_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:57.04178+00:00
-- url     : https://prove2.me/submissions/20d87065-72e0-4d56-a63c-c00b5be4d5de

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.PicCech
theorem _root_.solution {c : B} (hc : c ∈ (1 : Submodule A B)) (q : B) :
    c ⊗ₜ[A] q = (1 : B) ⊗ₜ[A] (c * q) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hc
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
end GlobalTheory.PicCech
