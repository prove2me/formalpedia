-- Prove2me | solution 1 for Formalism.L2.Th1.H.CharacterSumTripleLemmas.card_mul_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:59:31.046306+00:00
-- url     : https://prove2.me/submissions/1c2bf508-ee7a-40fc-928b-96e4c8d325bc

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Theorems.hex_20.hex_05.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_sum_shift
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.CharacterSumTripleLemmas
theorem _root_.solution {M' M Λ : AddSubgroup V} {R S : Finset V} (hR : IsReps M' Λ R)
    (hS : IsReps M Λ S) (hM : M' ≤ M) (T : V → ℂ)
    (hT : ∀ x ∈ Λ, ∀ t ∈ Λ, t ∈ M → T (x + t) = T x) :
    (S.card : ℂ) * ∑ x ∈ R, T x = (R.card : ℂ) * ∑ x ∈ S, T x := by
  have h1 : ∑ s ∈ S, ∑ x ∈ R, T (x + s) = (S.card : ℂ) * ∑ x ∈ R, T x := by
    rw [Finset.sum_congr rfl fun s hs =>
      sum_shift hR T (fun x hx t ht htM => hT x hx t ht (hM htM)) (hS.1 s hs)]
    simp
  have h2 : ∑ x ∈ R, ∑ s ∈ S, T (x + s) = (R.card : ℂ) * ∑ s ∈ S, T s := by
    have : ∀ x ∈ R, ∑ s ∈ S, T (x + s) = ∑ s ∈ S, T s := by
      intro x hx
      rw [← sum_shift hS T hT (hR.1 x hx)]
      exact Finset.sum_congr rfl fun s _ => by rw [add_comm]
    rw [Finset.sum_congr rfl this]
    simp
  rw [← h1, ← h2, Finset.sum_comm]
end Formalism.L2.Th1.H.CharacterSumTripleLemmas
