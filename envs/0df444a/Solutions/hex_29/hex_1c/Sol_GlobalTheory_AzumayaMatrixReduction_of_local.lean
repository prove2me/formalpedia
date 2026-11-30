-- Prove2me | solution 1 for GlobalTheory.AzumayaMatrixReduction.of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:03.238638+00:00
-- url     : https://prove2.me/submissions/542194ab-893f-4c64-b956-0b4f790f69c4

import Mathlib
import Definitions.hex_c3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChangeStatement
import Definitions.hex_f7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalRingQuotientPairwiseIsCoprimeIInfEqStatement
import Definitions.hex_23.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrtStatement
import Definitions.hex_1e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaMatrixOfFinitePadicAlgebraOfLocal
import Theorems.hex_e4.hex_3e.Thm_GlobalTheory_T_algEquiv_matrix_glue_crt
import Theorems.hex_cb.hex_d7.Thm_GlobalTheory_T_azumaya_base_change
import Theorems.hex_ed.hex_fc.Thm_GlobalTheory_T_exists_localRing_quotients_coprime_iInf_eq_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
open GlobalTheory GlobalTheory.AzumayaMatrixReduction
namespace GlobalTheory.AzumayaMatrixReduction
theorem _root_.solution : (∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A)) →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (A : Type) [CommRing A] [Algebra ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] (Λ : Type) [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ]
    (n : ℕ), Module.finrank A Λ = n ^ 2 → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by
  intro hloc ℓ _ A _ _ _ Λ _ _ _ _ n hn
  obtain ⟨ι, _, I, hlocI, hcop, hbot⟩ := GlobalTheory.T.exists_localRing_quotients_coprime_iInf_eq_bot ℓ A
  refine GlobalTheory.T.algEquiv_matrix_glue_crt A Λ ι I hcop hbot n fun i => ?_
  haveI := hlocI i
  haveI : IsAzumaya (A ⧸ I i) ((A ⧸ I i) ⊗[A] Λ) := GlobalTheory.T.azumaya_base_change A (A ⧸ I i) Λ
  haveI : Module.Finite ℤ_[ℓ] (A ⧸ I i) :=
    Module.Finite.of_surjective ((IsScalarTower.toAlgHom ℤ_[ℓ] A (A ⧸ I i)).toLinearMap)
      Ideal.Quotient.mk_surjective
  refine hloc ℓ (A ⧸ I i) ((A ⧸ I i) ⊗[A] Λ) n ?_
  haveI : Nontrivial A := (Ideal.Quotient.mk (I i)).domain_nontrivial
  rw [Module.finrank_baseChange, hn]
end GlobalTheory.AzumayaMatrixReduction
