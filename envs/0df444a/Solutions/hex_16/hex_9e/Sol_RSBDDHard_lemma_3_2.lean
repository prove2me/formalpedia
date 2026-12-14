-- Prove2me | solution 1 for RSBDDHard.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:38:03.743972+00:00
-- url     : https://prove2.me/submissions/304eb372-2506-42c6-8c06-1874c9260a37

import Mathlib
import Definitions.hex_87.hex_b7.Def_RSBDDHard_recipProd

set_option autoImplicit false

open RSBDDHard
open Polynomial

namespace P2M_169e4ec1

/-- Elements of `F` fixed by `y ↦ y ^ #K` lie in the image of `K`. -/
theorem mem_range_of_pow_card {K F : Type*} [Field K] [Fintype K] [Field F] [Algebra K F]
    (y : F) (hy : y ^ Fintype.card K = y) : y ∈ Set.range (algebraMap K F) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card K - X : K[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have hroots := FiniteField.roots_X_pow_card_sub_X K
  have hcard : Multiset.card (X ^ Fintype.card K - X : K[X]).roots
      = (X ^ Fintype.card K - X : K[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq K hq]
    simp
  have h := hmon.roots_map_of_card_eq_natDegree (algebraMap K F) hcard
  have hne : (X ^ Fintype.card K - X : K[X]).map (algebraMap K F) ≠ 0 :=
    Polynomial.map_monic_ne_zero hmon
  have hyroot : y ∈ ((X ^ Fintype.card K - X : K[X]).map (algebraMap K F)).roots := by
    rw [mem_roots hne]
    simp [hy]
  rw [← h, hroots] at hyroot
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hyroot
  exact ⟨a, ha⟩

theorem part3 (p : ℕ) [hp : Fact p.Prime] {K F : Type*} [Field K] [Field F] [Fintype F]
    [Algebra K F] [CharP F p] (E : ℕ) (hE : Module.finrank K F = E) (hpE : ¬ p ∣ E)
    (x : F) (hx : x ^ p - x ∈ Set.range (algebraMap K F)) :
    x ∈ Set.range (algebraMap K F) := by
  classical
  letI : Fintype K := Fintype.ofInjective (algebraMap K F) (algebraMap K F).injective
  have : CharP K p := (algebraMap K F).charP (algebraMap K F).injective p
  obtain ⟨m, -, hq⟩ := FiniteField.card K p
  obtain ⟨c, hc⟩ := hx
  have hfrob : ∀ a b : F, (a + b) ^ Fintype.card K = a ^ Fintype.card K + b ^ Fintype.card K :=
    fun a b => by
      have := map_add (FiniteField.frobeniusAlgHom K F) a b
      simpa [FiniteField.coe_frobeniusAlgHom] using this
  have hKfix : ∀ k : K, (algebraMap K F k) ^ Fintype.card K = algebraMap K F k := fun k => by
    rw [← map_pow, FiniteField.pow_card]
  have htp : (x ^ Fintype.card K - x) ^ p = x ^ Fintype.card K - x := by
    have h1 : (x ^ Fintype.card K - x) ^ p = (x ^ p) ^ Fintype.card K - x ^ p := by
      rw [sub_pow_char, ← pow_mul, ← pow_mul, mul_comm]
    have h2 : x ^ p = x + algebraMap K F c := by rw [hc]; ring
    rw [h1, h2, hfrob, hKfix]
    ring
  have htq : (x ^ Fintype.card K - x) ^ Fintype.card K = x ^ Fintype.card K - x := by
    have key : ∀ k : ℕ, (x ^ Fintype.card K - x) ^ (p ^ k) = x ^ Fintype.card K - x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, htp]
    have hk := key m
    rw [← hq] at hk
    exact hk
  have hnat : ∀ k : ℕ, ((k : F)) ^ Fintype.card K = (k : F) := fun k => by
    have := hKfix (k : K)
    simpa using this
  have hiter : ∀ k : ℕ, x ^ (Fintype.card K ^ k) = x + (k : F) * (x ^ Fintype.card K - x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, hfrob, mul_pow, hnat, htq]
      push_cast
      ring
  have hcardF : Fintype.card F = Fintype.card K ^ E := by
    rw [← hE]
    exact Module.card_eq_pow_finrank
  have hxE : x ^ (Fintype.card K ^ E) = x := by
    rw [← hcardF]
    exact FiniteField.pow_card x
  have hEt : (E : F) * (x ^ Fintype.card K - x) = 0 := by
    have := hiter E
    rw [hxE] at this
    linear_combination -this
  have hE0 : (E : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact hpE
  have ht0 : x ^ Fintype.card K - x = 0 := by
    rcases mul_eq_zero.mp hEt with h | h
    · exact absurd h hE0
    · exact h
  exact mem_range_of_pow_card x (sub_eq_zero.mp ht0)

theorem part4 (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    [CharP F p] (l : F) :
    ∏ a : ZMod p, (1 - C (l + algebraMap (ZMod p) F a) * X) =
      1 - X ^ (p - 1) - C (artinSchreier p l) * X ^ p := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  -- the product over `ZMod p` in `(ZMod p)[X]`
  have hZ : ∏ a : ZMod p, (X - C a) = (X ^ p - X : (ZMod p)[X]) := by
    have hq : 1 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    have hmon : (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).Monic := by
      apply monic_X_pow_sub
      rw [degree_X]
      exact_mod_cast hq
    have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    have hcard : Multiset.card (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).roots
        = (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).natDegree := by
      rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hq]
      simp
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
    rw [hroots, ZMod.card] at this
    exact this
  -- mapped to `F`
  have hF : ∏ a : ZMod p, (X - C (algebraMap (ZMod p) F a)) = (X ^ p - X : F[X]) := by
    have := congrArg (Polynomial.map (algebraMap (ZMod p) F)) hZ
    simpa [Polynomial.map_prod] using this
  -- shifted by `l`
  have hG : ∏ a : ZMod p, (X - C (l + algebraMap (ZMod p) F a)) =
      X ^ p - X - C (artinSchreier p l) := by
    have := congrArg (fun f => f.comp (X - C l)) hF
    simp only [prod_comp, sub_comp, X_comp, C_comp, pow_comp] at this
    rw [sub_pow_char] at this
    convert this using 1
    · apply Finset.prod_congr rfl
      intro a _
      rw [C_add]
      ring
    · rw [artinSchreier, C_sub, C_pow]
      ring
  -- reversal
  have hrevlin : ∀ c : F, reverse (X - C c) = 1 - C c * X := by
    intro c
    rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
  have hrevprod : ∀ (s : Finset (ZMod p)) (f : ZMod p → F[X]),
      reverse (∏ a ∈ s, f a) = ∏ a ∈ s, reverse (f a) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using reverse_C (1 : F)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]
  have hnat : (X ^ p - X - C (artinSchreier p l) : F[X]).natDegree = p := by
    rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_X_add_C]
    omega
  have hrevmain : reverse (X ^ p - X - C (artinSchreier p l) : F[X]) =
      1 - X ^ (p - 1) - C (artinSchreier p l) * X ^ p := by
    have hX : reflect p (X : F[X]) = X ^ (p - 1) := by
      have h1 : reflect p ((X : F[X]) ^ 1) = X ^ (p - 1) := by
        rw [reflect_monomial, revAt_le (by omega)]
      rwa [pow_one] at h1
    rw [reverse, hnat, reflect_sub, reflect_sub, reflect_monomial, reflect_C, hX,
      revAt_le le_rfl, Nat.sub_self, pow_zero]
  calc ∏ a : ZMod p, (1 - C (l + algebraMap (ZMod p) F a) * X)
      = ∏ a : ZMod p, reverse (X - C (l + algebraMap (ZMod p) F a)) := by
        simp only [hrevlin]
    _ = reverse (∏ a : ZMod p, (X - C (l + algebraMap (ZMod p) F a))) := (hrevprod _ _).symm
    _ = _ := by rw [hG, hrevmain]

end P2M_169e4ec1

open P2M_169e4ec1 in
theorem solution (p : ℕ) [Fact p.Prime] {K F : Type*} [Field K] [Field F] [Finite F]
    [Algebra K F] [Algebra (ZMod p) F] (E : ℕ) (γ : F)
    (hγ : IntermediateField.adjoin K {γ} = ⊤) (hE : Module.finrank K F = E) :
    (∀ z : K[X], z.degree < E → aeval γ z ∈ Set.range (algebraMap K F) → ∃ c : K, z = C c) ∧
    (∀ z : K[X], z.degree < E → aeval γ z = 0 → z = 0) ∧
    (¬ p ∣ E → ∀ x : F, artinSchreier p x ∈ Set.range (algebraMap K F) →
      x ∈ Set.range (algebraMap K F)) ∧
    (∀ l : F, ∏ a : ZMod p, (1 - C (l + algebraMap (ZMod p) F a) * X) =
      1 - X ^ (p - 1) - C (artinSchreier p l) * X ^ p) := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hint : IsIntegral K γ := IsIntegral.of_finite K γ
  have hdeg : (minpoly K γ).natDegree = E := by
    have := IntermediateField.adjoin.finrank hint
    rw [hγ, IntermediateField.finrank_top', hE] at this
    exact this.symm
  have hEpos : 0 < E := by
    rw [← hE]
    exact Module.finrank_pos
  have part2 : ∀ z : K[X], z.degree < E → aeval γ z = 0 → z = 0 := by
    intro z hz h0
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero K γ hne h0
    rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg] at h1
    exact absurd (lt_of_le_of_lt h1 hz) (lt_irrefl _)
  refine ⟨?_, part2, ?_, ?_⟩
  · rintro z hz ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h0 : aeval γ (z - C c) = 0 := by rw [map_sub, aeval_C, hc, sub_self]
    have hdz : (z - C c).degree < E := by
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hz ?_)
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hEpos)
    exact sub_eq_zero.mp (part2 _ hdz h0)
  · intro hpE x hx
    exact part3 p E hE hpE x hx
  · intro l
    exact part4 p l

