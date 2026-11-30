-- Prove2me | Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
-- name    : SYK_SuperConcentration_MajoranaBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:04:26.850876+00:00
-- url     : https://prove2.me/theorems/d55db58b-3947-5b98-9e06-9479fc5778b9
-- title:
--   Majorana Bound
-- statement:
--   Definitions and structural lemmas for Majorana Bound, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/MajoranaBound.lean

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_ca.hex_bc.Def_SYK_SuperConcentration_DensityMatrix
public import Mathlib.Analysis.Matrix.Normed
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
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped Matrix.Norms.Operator
namespace SYK
section FixedCore
variable {N q : ℕ}
abbrev Outside (A : InteractionIndex N (q - 1)) :=
  {j : Fin N // j ∉ A.1}
def extendInteraction (hq : 0 < q) (A : InteractionIndex N (q - 1))
    (j : Outside A) : InteractionIndex N q :=
  ⟨insert j.1 A.1, by
    rw [Finset.card_insert_of_notMem j.2, A.2]
    omega⟩
namespace MajoranaSystem
variable {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
end MajoranaSystem
abbrev ChosenPoint (I : InteractionIndex N q) :=
  {j : Fin N // j ∈ I.1}
def eraseChosenPoint (_hq : 0 < q) (I : InteractionIndex N q)
    (j : ChosenPoint I) : InteractionIndex N (q - 1) :=
  ⟨I.1.erase j.1, by
    rw [Finset.card_erase_of_mem j.2, I.2]⟩
def extensionEquiv (hq : 0 < q) :
    (Σ C : InteractionIndex N (q - 1), Outside C) ≃
      (Σ I : InteractionIndex N q, ChosenPoint I) where
  toFun p :=
    ⟨extendInteraction hq p.1 p.2,
      ⟨p.2.1, by simp [extendInteraction]⟩⟩
  invFun p :=
    ⟨eraseChosenPoint hq p.1 p.2,
      ⟨p.2.1, by simp [eraseChosenPoint]⟩⟩
  left_inv p := by
    rcases p with ⟨C, j⟩
    apply Sigma.ext
    · apply Subtype.ext
      simp [eraseChosenPoint, extendInteraction, j.2]
    · apply (Subtype.heq_iff_coe_eq (fun i ↦ by
        simp [eraseChosenPoint, extendInteraction, j.2])).2
      rfl
  right_inv p := by
    rcases p with ⟨I, j⟩
    apply Sigma.ext
    · apply Subtype.ext
      simp [eraseChosenPoint, extendInteraction, j.2]
    · apply (Subtype.heq_iff_coe_eq (fun i ↦ by
        simp [eraseChosenPoint, extendInteraction, j.2])).2
      rfl
end FixedCore
section ExactSYKBound
variable {N q : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
end ExactSYKBound
end SYK


