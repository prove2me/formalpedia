-- Prove2me | Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
-- name    : SYK_CLT_Chaos_CliffordSignParity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:58:34.482673+00:00
-- url     : https://prove2.me/theorems/bc7489d1-aebd-5f98-b6a1-64845ac835c9
-- title:
--   Clifford Sign Parity
-- statement:
--   Definitions and structural lemmas for Clifford Sign Parity, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
namespace SYK
namespace MajoranaSystem
variable {N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
def complementIndex (x : Fin N) : InteractionIndex N (N - 1) :=
  ⟨Finset.univ.erase x, by simp⟩
noncomputable def reflection (x : Fin N) : A := M.psiProduct (complementIndex x)
noncomputable def reflectionInv (x : Fin N) : A :=
  ((orderedIndices (complementIndex x)).reverse.map M.ψ).prod
@[expose] def swapInteractionIndex {q : ℕ} (i j : Fin N) (s : InteractionIndex N q) :
    InteractionIndex N q :=
  ⟨s.1.image (Equiv.swap i j), by
    rw [Finset.card_image_of_injective _ (Equiv.swap i j).injective, s.2]⟩
theorem swapInteractionIndex_swap {q : ℕ} (i j : Fin N)
    (s : InteractionIndex N q) :
    swapInteractionIndex i j (swapInteractionIndex i j s) = s := by
  apply Subtype.ext
  simp [swapInteractionIndex, Finset.image_image, Function.comp_def]
@[expose] def swapInteractionEquiv {q : ℕ} (i j : Fin N) :
    InteractionIndex N q ≃ InteractionIndex N q where
  toFun := swapInteractionIndex i j
  invFun := swapInteractionIndex i j
  left_inv := private_decl% swapInteractionIndex_swap i j
  right_inv := private_decl% swapInteractionIndex_swap i j
end MajoranaSystem
@[expose] def signCharacter {N q : ℕ} (s : Fin N → ℝ) (I : InteractionIndex N q) : ℝ :=
  ∏ x ∈ I.1, s x
@[expose] def IsEvenMultiIndex {N q : ℕ} (α : InteractionIndex N q → ℕ) : Prop :=
  ∀ x : Fin N, Even (∑ I with x ∈ I.1, α I)
@[expose] def IsOddMultiIndex {N q : ℕ} (α : InteractionIndex N q → ℕ) : Prop :=
  ¬ IsEvenMultiIndex α
end SYK


