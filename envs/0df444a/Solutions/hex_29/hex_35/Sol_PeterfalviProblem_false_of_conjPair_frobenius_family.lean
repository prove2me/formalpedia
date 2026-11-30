-- Prove2me | solution 1 for PeterfalviProblem.false_of_conjPair_frobenius_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:06:42.08552+00:00
-- url     : https://prove2.me/submissions/52f85ad9-a3cf-4b18-93dd-26d51b67493d

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Theorems.hex_33.hex_71.Thm_PeterfalviProblem_ConjPair_add
import Theorems.hex_49.hex_b8.Thm_PeterfalviProblem_ConjPair_neg
import Theorems.hex_5f.hex_68.Thm_PeterfalviProblem_ConjPair_right_eq_zero
import Theorems.hex_04.hex_27.Thm_PeterfalviProblem_false_of_conjPair_self
import Theorems.hex_6f.hex_74.Thm_PeterfalviProblem_ConjPair_chain
import Theorems.hex_94.hex_47.Thm_PeterfalviProblem_conjPair_aeval_of_frobenius_family
import Theorems.hex_23.hex_a4.Thm_PeterfalviProblem_aeval_frobEnd_eq_zero_of_pow
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_5e.hex_02.Thm_PeterfalviProblem_exists_aeval_frobEnd_eq_of_forall_imp
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open Polynomial
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {S S' : GaloisField p q} (hS0 : S ≠ 0)
    (hfam : ∀ j : ℕ, ConjPair data e (S ^ p ^ j) (S' ^ p ^ j)) : False := by
  subst hp
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hcp : ∀ c : (ZMod 3)[X],
      ConjPair data e (aeval (frobEnd 3 q) c S) (aeval (frobEnd 3 q) c S') :=
    conjPair_aeval_of_frobenius_family data hfam
  have haux : ∀ y : GaloisField 3 q, ∀ a b : (ZMod 3)[X],
      aeval (frobEnd 3 q) (a * b) y
        = aeval (frobEnd 3 q) a (aeval (frobEnd 3 q) b y) := by
    intro y a b
    rw [map_mul, Module.End.mul_apply]
  -- the graph property forces the annihilator inclusion
  have hann : ∀ c : (ZMod 3)[X],
      aeval (frobEnd 3 q) c S = 0 → aeval (frobEnd 3 q) c S' = 0 := by
    intro c h0
    have h := hcp c
    rw [h0] at h
    exact ConjPair.right_eq_zero h
  obtain ⟨a₀, ha₀⟩ := exists_aeval_frobEnd_eq_of_forall_imp 3 q hq0 hann
  -- chain reversal at the pair `(S, S')` and its `a₀`-translate
  have h1 : ConjPair data e S S' := by
    have h := hcp 1
    simpa using h
  have h2 : ConjPair data e S' (aeval (frobEnd 3 q) a₀ S') := by
    have h := hcp a₀
    rwa [ha₀] at h
  have h3 := ConjPair.chain data rfl h1 h2
  have hsq2 : aeval (frobEnd 3 q) a₀ S' = aeval (frobEnd 3 q) (a₀ * a₀) S := by
    rw [haux S a₀ a₀, ha₀]
  rw [hsq2] at h3
  -- subtract the `a₀²`-pair: the graph forces `a₀³ • S = S`
  have h5 := (hcp (a₀ * a₀)).add h3.neg
  rw [add_neg_cancel] at h5
  have h6 : aeval (frobEnd 3 q) (a₀ * a₀) S' = S :=
    add_neg_eq_zero.mp (ConjPair.right_eq_zero h5)
  -- `(a₀³ - 1) • S = 0`, and `(a₀ - 1)³ = a₀³ - 1` in characteristic three
  have h33 : aeval (frobEnd 3 q) (a₀ ^ 3) S = S := by
    have hpow : a₀ ^ 3 = (a₀ * a₀) * a₀ := by ring
    rw [hpow, haux S (a₀ * a₀) a₀, ha₀]
    exact h6
  have h7 : aeval (frobEnd 3 q) (a₀ ^ 3 - 1) S = 0 := by
    rw [map_sub, LinearMap.sub_apply, h33, map_one, Module.End.one_apply, sub_self]
  have : CharP ((ZMod 3)[X]) 3 :=
    charP_of_injective_ringHom (C_injective (R := ZMod 3)) 3
  have : ExpChar ((ZMod 3)[X]) 3 := .prime Nat.prime_three
  have hchar : (a₀ - 1) ^ 3 = a₀ ^ 3 - 1 := by
    rw [sub_pow_expChar, one_pow]
  have h8 : aeval (frobEnd 3 q) ((a₀ - 1) ^ 3) S = 0 := by
    rw [hchar]
    exact h7
  have hpq : ¬ (3 : ℕ) ∣ q := fun hdvd =>
    hq3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqprime).mp hdvd).symm)
  have h9 := aeval_frobEnd_eq_zero_of_pow 3 q hq0 hpq (by norm_num : (3 : ℕ) ≠ 0) h8
  rw [map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply] at h9
  have hSS : S' = S := by
    rw [← ha₀]
    exact sub_eq_zero.mp h9
  have hself : ConjPair data e S S := by
    have h := h1
    rwa [hSS] at h
  exact false_of_conjPair_self data rfl hqprime hqodd he hcube hexp hself hS0
end PeterfalviProblem
