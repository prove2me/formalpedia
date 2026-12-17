-- Prove2me | solution 1 for KDistinctLB.lemma_3_21
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:06:45.875508+00:00
-- url     : https://prove2.me/submissions/461a697f-46ec-4620-8064-2223ec11e37c

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical

open KDistinctLB

namespace KD321

variable {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod q) : star (zeta q a) = zeta q (-a) := by
  have h1 : zeta q (-a) = (zeta q a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

lemma dot_single (σ : Inp n q) (i : Fin n) (c : ZMod q) (y : Inp n q) :
    ∑ k, (σ + (Pi.single i c : Inp n q)) k * y k = (∑ k, σ k * y k) + c * y i := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

lemma dot_single_sub (σ : Inp n q) (i : Fin n) (c : ZMod q) (y : Inp n q) :
    ∑ k, (σ - (Pi.single i c : Inp n q)) k * y k = (∑ k, σ k * y k) - c * y i := by
  have := dot_single (σ - (Pi.single i c : Inp n q)) i c y
  simp only [sub_add_cancel] at this
  rw [this]
  ring

lemma fourier_apply (σ : Inp n q) (y : Inp n q) :
    KDistinctLB.fourier σ y = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * zeta q (∑ k, σ k * y k) := rfl

lemma zeta_mul_fourier (σ : Inp n q) (i : Fin n) (c : ZMod q) (y : Inp n q) :
    zeta q (c * y i) * KDistinctLB.fourier σ y = KDistinctLB.fourier (σ + Pi.single i c) y := by
  rw [fourier_apply, fourier_apply, dot_single, zeta_add]
  ring

lemma star_fourier_mul_zeta (σ : Inp n q) (i : Fin n) (c : ZMod q) (x : Inp n q) :
    star (KDistinctLB.fourier σ x) * zeta q (c * x i) =
      star (KDistinctLB.fourier (σ - Pi.single i c) x) := by
  rw [fourier_apply, fourier_apply, dot_single_sub, star_mul', star_mul', star_zeta, star_zeta]
  have hs : star (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hs, mul_assoc, ← zeta_add]
  congr 2
  ring

/-- A Fourier projector onto a family of supports invariant under changing coordinate `i`
commutes with the phase `O_{i,c}`. -/
lemma proj_comm (𝓛 : Set (Finset (Fin n))) (i : Fin n) (c : ZMod q)
    (h𝓛 : ∀ σ : Inp n q, supp (σ + Pi.single i c) ∈ 𝓛 ↔ supp σ ∈ 𝓛) (y x : Inp n q) :
    fourierProj (q := q) 𝓛 y x * zeta q (c * x i) =
      zeta q (c * y i) * fourierProj (q := q) 𝓛 y x := by
  unfold fourierProj
  rw [Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ σ : Inp n q, (if supp σ ∈ 𝓛 then KDistinctLB.fourier σ y *
      star (KDistinctLB.fourier σ x) else 0) * zeta q (c * x i) =
      if supp σ ∈ 𝓛 then KDistinctLB.fourier σ y *
        star (KDistinctLB.fourier (σ - Pi.single i c) x) else 0 := by
    intro σ
    split_ifs
    · rw [mul_assoc, star_fourier_mul_zeta]
    · simp
  have hR : ∀ σ : Inp n q, zeta q (c * y i) * (if supp σ ∈ 𝓛 then KDistinctLB.fourier σ y *
      star (KDistinctLB.fourier σ x) else 0) =
      if supp σ ∈ 𝓛 then KDistinctLB.fourier (σ + Pi.single i c) y *
        star (KDistinctLB.fourier σ x) else 0 := by
    intro σ
    split_ifs
    · rw [← mul_assoc, zeta_mul_fourier]
    · simp
  simp only [hL, hR]
  refine (Fintype.sum_equiv (Equiv.addRight (Pi.single i c : Inp n q)) _ _ (fun τ => ?_)).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  by_cases h : supp τ ∈ 𝓛
  · rw [if_pos h, if_pos ((h𝓛 τ).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((h𝓛 τ).mp h'))]

lemma supp_single_insert (σ : Inp n q) (i : Fin n) (c : ZMod q) :
    insert i (supp (σ + Pi.single i c)) = insert i (supp σ) := by
  ext k
  simp only [Finset.mem_insert, supp, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.add_apply]
  by_cases hk : k = i
  · simp [hk]
  · simp [hk, Pi.single_apply]

lemma fourierProj_add (L : M → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L) (μ : M)
    (i : Fin n) (y x : Inp n q) :
    fourierProj (q := q) (L μ) y x + fourierProj (q := q) (Ldel L i μ) y x =
      fourierProj (q := q) {S | insert i S ∈ L μ} y x := by
  unfold fourierProj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases h1 : supp σ ∈ L μ
  · have h2 : supp σ ∉ Ldel L i μ := fun h => h.1 h1
    have h3 : supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} :=
      (hL μ).2 _ _ (Finset.subset_insert i _) h1
    rw [if_pos h1, if_neg h2, if_pos h3, add_zero]
  · have h2 : supp σ ∈ Ldel L i μ ↔ supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} := by
      simp only [Ldel, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
    rw [if_neg h1, zero_add]
    by_cases h3 : supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ}
    · rw [if_pos (h2.mpr h3), if_pos h3]
    · rw [if_neg (fun h => h3 (h2.mp h)), if_neg h3]

lemma knowOpT_apply (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (μ : M)
    (j : I) (x : Inp n q) :
    P.knowOpT L μ j x = (if P.typ j = μ then
      ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) *
        fourierProj (q := q) (L μ) (P.str j) x := by
  show ∑ x', P.UpsT μ j x' * fourierProj (q := q) (L μ) x' x = _
  rw [Finset.sum_eq_single (P.str j)]
  · by_cases h : P.typ j = μ
    · simp [HiddenProblem.UpsT, h]
    · simp [HiddenProblem.UpsT, h]
  · intro b _ hb
    simp [HiddenProblem.UpsT, Ne.symm hb]
  · simp

end KD321

open KD321 in
theorem solution {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I]
    [Fintype R] (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : IsKnowledgeSystem L) (μ : M) (i : Fin n) (c : ZMod q) :
    P.knowOpT L μ * oracleX i c - P.oracleY i c * P.knowOpT L μ =
      P.oracleY i c * P.knowOpT (Ldel L i) μ - P.knowOpT (Ldel L i) μ * oracleX i c := by
  ext j x
  simp only [Matrix.sub_apply]
  have e1 : ∀ 𝓛 : M → Set (Finset (Fin n)),
      (P.knowOpT 𝓛 μ * oracleX i c) j x = P.knowOpT 𝓛 μ j x * zeta q (c * x i) := by
    intro 𝓛
    show ∑ x', P.knowOpT 𝓛 μ j x' * oracleX i c x' x = _
    rw [Finset.sum_eq_single x]
    · simp [oracleX, Matrix.diagonal_apply]
    · intro b _ hb
      simp [oracleX, Matrix.diagonal_apply, hb]
    · simp
  have e2 : ∀ 𝓛 : M → Set (Finset (Fin n)),
      (P.oracleY i c * P.knowOpT 𝓛 μ) j x = zeta q (c * P.str j i) * P.knowOpT 𝓛 μ j x := by
    intro 𝓛
    show ∑ j', P.oracleY i c j j' * P.knowOpT 𝓛 μ j' x = _
    rw [Finset.sum_eq_single j]
    · simp [HiddenProblem.oracleY, Matrix.diagonal_apply]
    · intro b _ hb
      simp [HiddenProblem.oracleY, Matrix.diagonal_apply, Ne.symm hb]
    · simp
  rw [e1, e1, e2, e2, knowOpT_apply, knowOpT_apply]
  have hinv : ∀ σ : Inp n q, supp (σ + Pi.single i c) ∈ {S : Finset (Fin n) | insert i S ∈ L μ} ↔
      supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} := by
    intro σ
    simp only [Set.mem_setOf_eq, supp_single_insert]
  have hc := proj_comm {S : Finset (Fin n) | insert i S ∈ L μ} i c hinv (P.str j) x
  rw [← fourierProj_add L hL μ i] at hc
  linear_combination ((if P.typ j = μ then
      ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)) * hc
