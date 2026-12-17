-- Prove2me | solution 1 for OracleDistill.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:33:10.529989+00:00
-- url     : https://prove2.me/submissions/1ee17b09-8196-4fba-8c64-0e1df11f714e

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace A8Lemma24

open scoped symmDiff

/-- The character `χ_T(z) = (-1)^{|{i ∈ T : z_i = 1}|}` of the Boolean cube. -/
noncomputable def chi {n : ℕ} (T : Finset (Fin n)) (z : Bits n) : ℝ :=
  ∏ i, (if i ∈ T ∧ z i = true then -1 else 1)

/-- The Fourier coefficient `F(T) = Σ_z χ_T(z) |Θ(z)|²`. -/
noncomputable def F {n : ℕ} (Θ : Bits n → ℂ) (T : Finset (Fin n)) : ℝ :=
  ∑ z, chi T z * ‖Θ z‖ ^ 2

/-- The support of a bitstring. -/
def supp {n : ℕ} (a : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => a i = true

lemma chi_empty {n : ℕ} (z : Bits n) : chi ∅ z = 1 := by
  simp [chi]

lemma chi_false {n : ℕ} (T : Finset (Fin n)) : chi T (fun _ => false) = 1 := by
  simp [chi]

lemma chi_mul {n : ℕ} (A B : Finset (Fin n)) (z : Bits n) :
    chi A z * chi B z = chi (A ∆ B) z := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hz : z i = true <;>
    simp [hA, hB, hz, Finset.mem_symmDiff]

lemma chi_subset {n : ℕ} (U : Finset (Fin n)) (z : Bits n) :
    chi U z = ∏ i ∈ U, (if z i = true then (-1 : ℝ) else 1) := by
  unfold chi
  have h : ∀ i, (if i ∈ U ∧ z i = true then (-1 : ℝ) else 1) =
      if i ∈ U then (if z i = true then -1 else 1) else 1 := by
    intro i
    by_cases hU : i ∈ U <;> simp [hU]
  simp_rw [h]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma sgn_eq {n : ℕ} (a z : Bits n) : sgn a z = ((chi (supp a) z : ℝ) : ℂ) := by
  unfold sgn dotB chi supp
  rw [← Finset.prod_const, Finset.prod_filter]
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  by_cases ha : a i = true <;> by_cases hz : z i = true <;> simp [ha, hz]

lemma ip_eq {n : ℕ} (Θ : Bits n → ℂ) (a b : Bits n) :
    ip Θ ((zStr a * zStr b) *ᵥ Θ) = ((F Θ (supp a ∆ supp b) : ℝ) : ℂ) := by
  unfold ip F
  push_cast
  apply Finset.sum_congr rfl
  intro z _
  rw [zStr, zStr, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, sgn_eq, sgn_eq,
    ← chi_mul]
  push_cast
  rw [← Complex.mul_conj', Complex.star_def]
  ring

/-- `1[z|_S = s|_S] = 2^{-|S|} Σ_{U ⊆ S} χ_U(z) χ_U(s)`. -/
lemma ind_eq {n : ℕ} (S : Finset (Fin n)) (z s : Bits n) :
    (if ∀ i ∈ S, z i = s i then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ S.card * ∑ U ∈ S.powerset, chi U z * chi U s := by
  have h0 : (if ∀ i ∈ S, z i = s i then (1 : ℝ) else 0) =
      ∏ i ∈ S, (if z i = s i then (1 : ℝ) else 0) := by
    rw [Finset.prod_boole]
    by_cases h : ∀ i ∈ S, z i = s i <;> simp [h]
  have h1 : (if ∀ i ∈ S, z i = s i then (1 : ℝ) else 0) =
      ∏ i ∈ S, (1 / 2 : ℝ) * (1 + (if z i = true then (-1 : ℝ) else 1) *
        (if s i = true then (-1 : ℝ) else 1)) := by
    rw [h0]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hz : z i = true <;> by_cases hs : s i = true <;> simp [hz, hs] <;> norm_num
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  rw [chi_subset, chi_subset, ← Finset.prod_mul_distrib]

/-- The marginal on `S` in terms of the Fourier coefficients. -/
lemma marg_eq {n : ℕ} (Θ : Bits n → ℂ) (S : Finset (Fin n)) (s : Bits n) :
    (∑ z : Bits n, if ∀ i ∈ S, z i = s i then ‖Θ z‖ ^ 2 else 0) =
      (1 / 2 : ℝ) ^ S.card * ∑ U ∈ S.powerset, chi U s * F Θ U := by
  have h : ∀ z : Bits n, (if ∀ i ∈ S, z i = s i then ‖Θ z‖ ^ 2 else 0) =
      (if ∀ i ∈ S, z i = s i then (1 : ℝ) else 0) * ‖Θ z‖ ^ 2 := by
    intro z
    split_ifs <;> simp
  simp_rw [h, ind_eq, F, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro z _
  ring

lemma F_empty {n : ℕ} (Θ : Bits n → ℂ) (hΘ : IsUnitVec Θ) : F Θ ∅ = 1 := by
  simp only [F, chi_empty, one_mul]
  exact hΘ

/-- The EOC are equivalent to the vanishing of the Fourier coefficients of order `1, …, 2r`. -/
lemma eoc_iff {n : ℕ} (Θ : Bits n → ℂ) (hΘ : IsUnitVec Θ) (r : ℕ) :
    EOC Θ r ↔ ∀ U : Finset (Fin n), U.card ≤ 2 * r → U.Nonempty → F Θ U = 0 := by
  constructor
  · intro h U hU hne
    obtain ⟨U1, hU1, hcard1⟩ := Finset.exists_subset_card_eq (min_le_left U.card r)
    let a : Bits n := fun i => decide (i ∈ U1)
    let b : Bits n := fun i => decide (i ∈ U \ U1)
    have ha : supp a = U1 := by ext i; simp [supp, a]
    have hb : supp b = U \ U1 := by ext i; simp [supp, b]
    have hwa : weight a ≤ r := by
      have : weight a = (supp a).card := rfl
      rw [this, ha, hcard1]
      exact min_le_right _ _
    have hwb : weight b ≤ r := by
      have : weight b = (supp b).card := rfl
      rw [this, hb, Finset.card_sdiff_of_subset hU1, hcard1]
      omega
    have hsd : supp a ∆ supp b = U := by
      rw [ha, hb]
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨⟨h1, _⟩, _⟩)
        · exact hU1 h1
        · exact h1
      · intro hi
        by_cases h1 : i ∈ U1
        · exact Or.inl ⟨h1, fun h2 => h2.2 h1⟩
        · exact Or.inr ⟨⟨hi, h1⟩, h1⟩
    have hab : a ≠ b := by
      intro hab
      have : U1 = U \ U1 := by
        have hs : supp a = supp b := by rw [hab]
        rw [ha, hb] at hs
        exact hs
      obtain ⟨x, hx⟩ := hne
      by_cases hx1 : x ∈ U1
      · have := this ▸ hx1
        exact (Finset.mem_sdiff.mp this).2 hx1
      · have h2 : x ∈ U \ U1 := Finset.mem_sdiff.mpr ⟨hx, hx1⟩
        rw [← this] at h2
        exact hx1 h2
    have := h a b hwa hwb
    rw [if_neg hab, ip_eq, hsd] at this
    exact_mod_cast this
  · intro h a b ha hb
    rw [ip_eq]
    by_cases hab : a = b
    · rw [if_pos hab, hab, symmDiff_self, Finset.bot_eq_empty, F_empty Θ hΘ]
      simp
    · rw [if_neg hab]
      have hne : supp a ≠ supp b := by
        intro hs
        apply hab
        funext i
        have : i ∈ supp a ↔ i ∈ supp b := by rw [hs]
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1 : a i <;> cases h2 : b i <;> simp_all
      have hcard : (supp a ∆ supp b).card ≤ 2 * r := by
        calc (supp a ∆ supp b).card ≤ (supp a ∪ supp b).card :=
              Finset.card_le_card Finset.symmDiff_subset_union
          _ ≤ (supp a).card + (supp b).card := Finset.card_union_le _ _
          _ ≤ 2 * r := by
              have h1 : weight a = (supp a).card := rfl
              have h2 : weight b = (supp b).card := rfl
              omega
      rw [h _ hcard (Finset.symmDiff_nonempty.mpr hne)]
      simp

end A8Lemma24

open A8Lemma24 in
/-- **Lemma 24** (Error orthogonality as uniform marginals; arXiv:2609.31596v1, Lemma 24, p. 64). The
seed state `|Θ_s⟩` satisfies the EOC (A2) if and only if its computational-basis distribution
`p(z) = |⟨z|Θ_s⟩|²` has uniform marginal distributions on every subset of at most `2r` bits.
(The seed is a unit vector; the marginal on `S` of the assignment `s|_S` is `2^{-|S|}`.) -/
theorem solution {n : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (r : ℕ) :
    EOC Θs r ↔ ∀ S : Finset (Fin n), S.card ≤ 2 * r → ∀ s : Bits n,
      (∑ z : Bits n, if ∀ i ∈ S, z i = s i then ‖Θs z‖ ^ 2 else 0) = (1 / 2 : ℝ) ^ S.card := by
  rw [eoc_iff Θs hΘ r]
  constructor
  · intro h S hS s
    rw [marg_eq, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · rw [chi_empty, F_empty Θs hΘ, mul_one, mul_one]
    · intro U hU hne
      rw [h U ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hS)
        (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · intro h0
      exact absurd (Finset.empty_mem_powerset S) h0
  · intro h
    -- strong induction on the size of `U`
    have key : ∀ k : ℕ, ∀ U : Finset (Fin n), U.card = k → k ≤ 2 * r → U.Nonempty →
        F Θs U = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro U hUk hk hne
        have hm := h U (hUk ▸ hk) (fun _ => false)
        rw [marg_eq] at hm
        have hsum : ∑ V ∈ U.powerset, chi V (fun _ => false) * F Θs V = 1 := by
          have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ U.card := by positivity
          have := hm
          field_simp at this
          linarith [this]
        simp only [chi_false, one_mul] at hsum
        have hne' : (∅ : Finset (Fin n)) ≠ U := (Finset.nonempty_iff_ne_empty.mp hne).symm
        rw [Finset.sum_eq_add (∅ : Finset (Fin n)) U hne'] at hsum
        · rw [F_empty Θs hΘ] at hsum
          linarith
        · intro V hV hVne
          have hVU : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp hV, hVne.2⟩
          have hlt : V.card < k := hUk ▸ Finset.card_lt_card hVU
          exact ih V.card hlt V rfl (by omega) (Finset.nonempty_iff_ne_empty.mpr hVne.1)
        · intro h0
          exact absurd (Finset.empty_mem_powerset U) h0
        · intro h0
          exact absurd (Finset.mem_powerset_self U) h0
    intro U hU hne
    exact key U.card U rfl hU hne
