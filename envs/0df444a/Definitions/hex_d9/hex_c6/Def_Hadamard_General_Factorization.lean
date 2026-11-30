-- Prove2me | Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
-- name    : Hadamard_General_Factorization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:38:37.434662+00:00
-- url     : https://prove2.me/theorems/d9c6605e-e621-4ecc-bd6c-7781fc790809
-- title:
--   Factorization
-- statement:
--   Definitions and structural lemmas for Factorization, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
namespace Hadamard
namespace General
noncomputable def canonicalProductZeroSetMultiplicityRank
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (p : ℕ) (s : ℂ) : ℂ :=
  ∏' i : Z.ZeroWithMultiplicity, weierstrass_E p (s / Z.zWithMultiplicity i)
@[simp] lemma canonicalProductZeroSetMultiplicityRank_one
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z 1 s =
      Z.canonicalProductZeroSetMultiplicity s := rfl
noncomputable def sigmaFiberSplitEquiv
    {ι : Type 0} [DecidableEq ι] {m : ι → ℕ} (b : ι) :
    (Σ i : ι, Fin (m i)) ≃
      Fin (m b) ⊕ (Σ i : {i : ι // i ≠ b}, Fin (m i.val)) :=
  { toFun := fun j =>
      if h : j.1 = b then Sum.inl (h ▸ j.2)
      else Sum.inr ⟨⟨j.1, h⟩, j.2⟩
    invFun := fun x =>
      match x with
      | Sum.inl k => ⟨b, k⟩
      | Sum.inr j => ⟨j.1.val, j.2⟩
    left_inv := fun ⟨i, k⟩ => by
      simp only
      split_ifs with h
      · subst h; rfl
      · rfl
    right_inv := fun x => by
      match x with
      | Sum.inl k => simp
      | Sum.inr ⟨⟨i, hi⟩, k⟩ => simp [hi] }
end General
end Hadamard
set_option linter.style.longFile 3400


