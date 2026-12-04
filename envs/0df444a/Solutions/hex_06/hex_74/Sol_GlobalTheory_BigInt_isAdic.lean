-- Prove2me | solution 1 for GlobalTheory.BigInt.isAdic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:59.223208+00:00
-- url     : https://prove2.me/submissions/ba56d292-318a-4a30-8ddf-6d1a7e9c66d1

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Theorems.hex_cd.hex_db.Thm_GlobalTheory_BigInt_mem_pow_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {C : Type} [NormedField C] [IsUltrametricDist C]
variable {F : Subfield C}
variable {π : ints F} (h0 : (π : C) ≠ 0) (h1 : ‖(π : C)‖ < 1)
  (hπ : ∀ y ∈ F, ‖y‖ < 1 → ‖y‖ ≤ ‖(π : C)‖)
include h0 h1 hπ
namespace GlobalTheory.BigInt
theorem _root_.solution [IsDiscreteValuationRing (ints F)] : IsAdic (IsLocalRing.maximalIdeal (ints F)) := by
  have hs : ∀ n : ℕ, ((IsLocalRing.maximalIdeal (ints F) ^ n : Ideal (ints F)) : Set (ints F)) =
      Metric.closedBall 0 (‖(π : C)‖ ^ n) := fun n => by
    ext x
    rw [SetLike.mem_coe, mem_pow_iff h0 h1 hπ, mem_closedBall_zero_iff]
    rfl
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs' => ?_⟩
  · rw [hs]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_pos (norm_pos_iff.2 h0) n).ne'
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hs'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
    exact ⟨n, by rw [hs]; exact (Metric.closedBall_subset_ball hn).trans h⟩
end GlobalTheory.BigInt
