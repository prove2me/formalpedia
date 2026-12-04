-- Prove2me | solution 1 for AdditiveConvexity.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:36:28.148196+00:00
-- url     : https://prove2.me/submissions/863c0039-f79d-470b-8ab1-835f8d1c31f3

import Mathlib
import Definitions.hex_7b.hex_4b.Def_AdditiveConvexity_chainDomain
import Definitions.hex_87.hex_ba.Def_AdditiveConvexity_IncreasingInCoord
import Definitions.hex_c6.hex_c2.Def_AdditiveConvexity_IsAdditivelyConvexOn
import Definitions.hex_26.hex_ac.Def_AdditiveConvexity_SlopeLEInCoord
import Definitions.hex_b4.hex_0c.Def_AdditiveConvexity_transformSet
import Theorems.hex_4e.hex_f9.Thm_AdditiveConvexity_equation_EC_7
import Theorems.hex_80.hex_5c.Thm_AdditiveConvexity_sensitivity_preserved

open AdditiveConvexity

lemma ac_chainDomain_convex {I : Set ℝ} (hI : Convex ℝ I) (n : ℕ) :
    Convex ℝ (chainDomain I n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hI hx.1 hy.1 ha hb hab
  · intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

lemma ac_proj_convex {I : Set ℝ} (hI : Convex ℝ I) (n : ℕ) (i : Fin (n + 1)) :
    Convex ℝ ((fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n) :=
  (ac_chainDomain_convex hI n).linear_image (LinearMap.proj i)

lemma ac_proj_sub {I : Set ℝ} (n : ℕ) (i : Fin (n + 1)) :
    (fun x : Fin (n + 1) → ℝ => x i) '' chainDomain I n ⊆ (upperClosure I : Set ℝ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_upperClosure.2 ⟨x 0, hx.1, hx.2 (Fin.zero_le i)⟩

theorem solution {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {I : Set ℝ} (hI : Convex ℝ I)
    {f g : (Fin (n + 1) → ℝ) → ℝ}
    (hconv : IsAdditivelyConvexOn (chainDomain I n) f)
    (hmono : ∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) f m)
    (hg : ∀ x ∈ chainDomain I n, IsLeast (f '' transformSet I k x) (g x)) :
    IsAdditivelyConvexOn (chainDomain I n) g ∧
      (∀ m : Fin (n + 1), 1 ≤ m.val → m.val ≤ k → IncreasingInCoord (chainDomain I n) g m) ∧
      ∀ m : Fin (n + 1), 1 ≤ m.val → ∀ a : ℝ,
        SlopeLEInCoord (chainDomain I n) f m a → SlopeLEInCoord (chainDomain I n) g m a := by
  obtain ⟨_, φ, hφ⟩ := hconv
  obtain ⟨G, H, hG, hHc, _, hgx⟩ := equation_EC_7 hk1 hkn hI hφ hmono hg
  set ψ : Fin (n + 1) → ℝ → ℝ := fun i t =>
    if i.val ≤ k then G i t else if i.val = k + 1 then φ i t + H t else φ i t with hψ
  have hsum : ∀ x ∈ chainDomain I n, g x = ∑ i, ψ i (x i) := by
    intro x hx
    rw [hgx x hx, Finset.sum_filter, Finset.sum_filter]
    have hD : (if h : k < n then H (x ⟨k + 1, by omega⟩) else 0) =
        ∑ i : Fin (n + 1), if i.val = k + 1 then H (x i) else 0 := by
      split_ifs with h
      · rw [Finset.sum_eq_single (⟨k + 1, by omega⟩ : Fin (n + 1))]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro hb'
          exact hb (Fin.ext hb')
        · simp
      · refine (Finset.sum_eq_zero ?_).symm
        intro i _
        rw [if_neg]
        omega
    rw [hD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [hψ]
    split_ifs <;> first | (exfalso; omega) | ring
  refine ⟨⟨ac_chainDomain_convex hI n, ψ, ?_, hsum⟩, ?_, ?_⟩
  · intro i
    by_cases h1 : i.val ≤ k
    · have : ψ i = G i := by
        funext t; simp only [hψ, if_pos h1]
      rw [this]
      exact (hG i h1).1
    · by_cases h2 : i.val = k + 1
      · have : ψ i = φ i + H := by
          funext t; simp only [hψ, if_neg h1, if_pos h2, Pi.add_apply]
        rw [this]
        exact (hφ.1 i).add (hHc.subset (ac_proj_sub n i) (ac_proj_convex hI n i))
      · have : ψ i = φ i := by
          funext t; simp only [hψ, if_neg h1, if_neg h2]
        rw [this]
        exact hφ.1 i
  · intro m _ hmk x hx x' hx' hagree hle
    rw [hsum x hx, hsum x' hx', ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have hrest : ∑ i ∈ Finset.univ.erase m, ψ i (x i) = ∑ i ∈ Finset.univ.erase m, ψ i (x' i) :=
      Finset.sum_congr rfl fun i hi => by rw [hagree i (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    have hm : ψ m = G m := by
      funext t; simp only [hψ, if_pos hmk]
    rw [hm]
    have := (hG m hmk).2 ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ hle
    linarith
  · intro m hm a hf
    exact sensitivity_preserved hk1 hkn hI hmono hg m hm a hf
