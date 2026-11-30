-- Prove2me | Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
-- name    : SYK_Model_Majorana
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:56:36.820494+00:00
-- url     : https://prove2.me/theorems/67b4d05e-d419-5a7f-b82f-6d25dbcb06e1
-- title:
--   Majorana
-- statement:
--   Definitions and structural lemmas for Majorana, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/Majorana.lean

module
public import Definitions.hex_d7.hex_52.Def_SYK_Model_Definitions
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators ComplexConjugate
namespace SYK
structure MajoranaSystem (N : ℕ) (A : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] where
  /-- The Majorana generators. -/
  ψ : Fin N → A
  /-- The canonical anticommutation relations `ψᵢψⱼ + ψⱼψᵢ = 2δᵢⱼ`. -/
  majorana_rel :
    ∀ i j, ψ i * ψ j + ψ j * ψ i = if i = j then 2 else 0
  /-- Each generator is self-adjoint. -/
  self_adjoint : ∀ i, star (ψ i) = ψ i
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
@[expose] def psiProduct (s : InteractionIndex N q) : A :=
  ((orderedIndices s).map M.ψ).prod
end MajoranaSystem
@[expose] def phase (q : ℕ) : ℂ := Complex.I ^ (q / 2)
namespace MajoranaSystem
variable {N q : ℕ} {A : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (M : MajoranaSystem N A)
@[expose] noncomputable def interactionOperator (s : InteractionIndex N q) : A :=
  phase q • M.psiProduct s
end MajoranaSystem
@[expose] noncomputable def hamiltonian
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (P : Params) (M : MajoranaSystem P.N A)
    (J : InteractionIndex P.N P.q → ℝ) : A :=
  ∑ s, ((J s : ℝ) : ℂ) • M.interactionOperator s
end SYK


