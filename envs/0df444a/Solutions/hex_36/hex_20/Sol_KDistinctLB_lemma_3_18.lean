-- Prove2me | solution 1 for KDistinctLB.lemma_3_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:11:11.611556+00:00
-- url     : https://prove2.me/submissions/07793165-f542-439c-87a8-dc81b3f09099

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Theorems.hex_61.hex_b7.Thm_KDistinctLB_proposition_3_2
import Theorems.hex_9c.hex_05.Thm_KDistinctLB_lemma_3_12

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical

open KDistinctLB

open scoped Kronecker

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

namespace KD322

open KD321

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma app_apply' {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_diag' {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (p : ι) : app (Matrix.diagonal d) v p = d p * v p := by
  rw [app_apply']
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma app_liftA' {ι κ α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (j : κ) (a : α) :
    app (liftA K) v (j, a) = ∑ x, K j x * v (x, a) := by
  rw [app_apply', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [liftA, Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
  · simp

lemma app_psiDel (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (v : EuclideanSpace ℂ (Inp n q × Reg n q W)) (j : I) (a : Reg n q W) :
    app (P.psiDel (W := W) L) v (j, a) = ∑ x, P.knowOp (Ldel L a.1.1) j x * v (x, a) := by
  rw [app_apply', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [HiddenProblem.psiDel]
  · intro b _ hb
    simp [HiddenProblem.psiDel, Ne.symm hb]
  · simp

/-- The entrywise form of Lemma 3.21. -/
lemma entry_id (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : IsKnowledgeSystem L) (μ : M) (i : Fin n) (c : ZMod q) (j : I) (x : Inp n q) :
    P.knowOpT L μ j x * zeta q (c * x i) - zeta q (c * P.str j i) * P.knowOpT L μ j x =
      zeta q (c * P.str j i) * P.knowOpT (Ldel L i) μ j x -
        P.knowOpT (Ldel L i) μ j x * zeta q (c * x i) := by
  rw [knowOpT_apply, knowOpT_apply]
  have hinv : ∀ σ : Inp n q, supp (σ + Pi.single i c) ∈ {S : Finset (Fin n) | insert i S ∈ L μ} ↔
      supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} := by
    intro σ
    simp only [Set.mem_setOf_eq, supp_single_insert]
  have hc := proj_comm {S : Finset (Fin n) | insert i S ∈ L μ} i c hinv (P.str j) x
  rw [← fourierProj_add L hL μ i] at hc
  linear_combination ((if P.typ j = μ then
      ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)) * hc

lemma knowOp_apply (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (j : I)
    (x : Inp n q) :
    P.knowOp L j x = ∑ μ, ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * P.knowOpT L μ j x := by
  unfold HiddenProblem.knowOp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

lemma entry_id' (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : IsKnowledgeSystem L) (i : Fin n) (c : ZMod q) (j : I) (x : Inp n q) :
    P.knowOp L j x * zeta q (c * x i) - zeta q (c * P.str j i) * P.knowOp L j x =
      zeta q (c * P.str j i) * P.knowOp (Ldel L i) j x -
        P.knowOp (Ldel L i) j x * zeta q (c * x i) := by
  rw [knowOp_apply, knowOp_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have := entry_id P L hL μ i c j x
  linear_combination ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * this

end KD322


namespace KD318

open KD321 KD322

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma char_sum (σ : Inp n q) (hσ : σ ≠ 0) :
    ∑ x : Inp n q, zeta q (∑ i, σ i * x i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ (funext h)
  set e : Inp n q := Pi.single i0 1 with he
  have hge : zeta q (∑ i, σ i * e i) ≠ 1 := by
    have : ∑ i, σ i * e i = σ i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [he]
      · intro b _ hb
        simp [he, Pi.single_apply, hb]
      · simp
    rw [this, zeta_eq_std]
    intro h1
    apply hi0
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
    exact ZMod.injective_stdAddChar h1
  have hshift : ∑ x : Inp n q, zeta q (∑ i, σ i * x i) =
      zeta q (∑ i, σ i * e i) * ∑ x : Inp n q, zeta q (∑ i, σ i * x i) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_addLeft, Pi.add_apply, mul_add, Finset.sum_add_distrib, zeta_add]
  have h1 : (1 - zeta q (∑ i, σ i * e i)) * ∑ x : Inp n q, zeta q (∑ i, σ i * x i) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hge
  · exact h

lemma card_inp : ((Fintype.card (Inp n q) : ℕ) : ℂ) = ((q : ℂ) ^ n) := by
  simp [Inp, Fintype.card_fun, ZMod.card]

/-- Completeness of the Fourier basis: `Σ_σ |σ̂⟩⟨σ̂| = I`. -/
lemma fourier_complete (y x : Inp n q) :
    ∑ σ : Inp n q, KDistinctLB.fourier σ y * star (KDistinctLB.fourier σ x) =
      if y = x then 1 else 0 := by
  have hterm : ∀ σ : Inp n q, KDistinctLB.fourier σ y * star (KDistinctLB.fourier σ x) =
      (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) *
        zeta q (∑ k, (y - x) k * σ k) := by
    intro σ
    rw [KD321.fourier_apply, KD321.fourier_apply, star_mul', star_zeta]
    have hs : star (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [hs]
    have : zeta q (∑ k, σ k * y k) * zeta q (-∑ k, σ k * x k) =
        zeta q (∑ k, (y - x) k * σ k) := by
      rw [← zeta_add]
      congr 1
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]
      congr 1
      · exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      · congr 1
        exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [← this]
    ring
  simp only [hterm, ← Finset.mul_sum]
  by_cases hyx : y = x
  · subst hyx
    simp only [sub_self, Pi.zero_apply, zero_mul, Finset.sum_const_zero, if_true]
    have hz : zeta q 0 = 1 := by rw [zeta_eq_std, AddChar.map_zero_eq_one]
    simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_inp]
    have hpos : (0 : ℝ) < (q : ℝ) ^ n := by
      have := NeZero.ne q
      positivity
    have hsq : ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) =
        (q : ℂ) ^ n := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      push_cast
      ring
    have hne : ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr hpos
      exact_mod_cast this.ne'
    rw [← hsq]
    field_simp
  · rw [char_sum (y - x) (sub_ne_zero.mpr hyx), mul_zero, if_neg hyx]

lemma typeProb_ge (P : HiddenProblem n q M I R) (hP : ∀ j, 0 ≤ P.prob j) (j : I) :
    P.prob j ≤ P.typeProb (P.typ j) := by
  unfold HiddenProblem.typeProb
  have := Finset.single_le_sum (f := fun j' => if P.typ j' = P.typ j then P.prob j' else 0)
    (fun j' _ => by split_ifs; exact hP j'; exact le_refl 0) (Finset.mem_univ j)
  simpa using this

lemma knowOp_split (P : HiddenProblem n q M I R) (hP : ∀ j, 0 ≤ P.prob j)
    (L : M → Set (Finset (Fin n))) (j : I) (x : Inp n q) :
    P.knowOp L j x + P.knowOp (Lminus L) j x = P.Ups j x := by
  rw [knowOp_apply, knowOp_apply, ← Finset.sum_add_distrib]
  have hterm : ∀ μ, ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * P.knowOpT L μ j x +
      ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * P.knowOpT (Lminus L) μ j x =
      ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * ((if P.typ j = μ then
        ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) *
          (if P.str j = x then 1 else 0)) := by
    intro μ
    rw [knowOpT_apply, knowOpT_apply, ← mul_add, ← mul_add, ← fourier_complete]
    congr 2
    unfold fourierProj
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases h : supp σ ∈ L μ
    · have h' : supp σ ∉ Lminus L μ := by simp [Lminus, h]
      rw [if_pos h, if_neg h', add_zero]
    · have h' : supp σ ∈ Lminus L μ := by simp [Lminus, h]
      rw [if_neg h, if_pos h', zero_add]
  simp only [hterm]
  rw [Finset.sum_eq_single (P.typ j)]
  · simp only [if_true]
    unfold HiddenProblem.Ups
    by_cases hx : P.str j = x
    · simp only [hx, if_true, mul_one]
      rw [← Complex.ofReal_mul]
      congr 1
      by_cases hμ : P.typeProb (P.typ j) = 0
      · have hpj : P.prob j = 0 := le_antisymm (hμ ▸ typeProb_ge P hP j) (hP j)
        simp [hμ, hpj]
      · have hμpos : 0 < P.typeProb (P.typ j) :=
          lt_of_le_of_ne (le_trans (hP j) (typeProb_ge P hP j)) (Ne.symm hμ)
        rw [← Real.sqrt_mul hμpos.le]
        congr 1
        field_simp
    · simp [hx]
  · intro μ _ hμ
    simp [Ne.symm hμ]
  · simp

end KD318

open KD321 KD322 KD318 in
theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (hP : P.IsDistribution) (L : M → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L)
    (A : QueryAlg n q W R) (T : ℕ) (γ δ : ℝ) (hγ : 0 ≤ γ)
    (hac : P.IsACSub γ
      (Submodule.map (Matrix.toEuclideanLin (P.knowOp (Lminus L))) (Xle n q T)))
    (hδ : ‖app (liftA (P.knowOp L)) (A.psi' T)‖ ≤ δ) :
    P.successProb A T ≤ (γ + δ) ^ 2 := by
  set φ := A.psi' T with hφdef
  set u := app (liftA (P.knowOp L)) φ with hu
  set v := app (liftA (P.knowOp (Lminus L))) φ with hv
  have huv : app (liftA P.Ups) φ = u + v := by
    ext ⟨j, a⟩
    simp only [hu, hv, PiLp.add_apply, app_liftA']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← knowOp_split P hP.1 L j x]
    ring
  have hφ : InTensor (Xle n q T) φ := (KDistinctLB.proposition_3_2 A T).2
  have hvac : P.IsStronglyAC γ v := by
    refine ⟨_, hac, fun a => ?_⟩
    have : (WithLp.toLp 2 fun i => v (i, a) : EuclideanSpace ℂ I) =
        Matrix.toEuclideanLin (P.knowOp (Lminus L)) (WithLp.toLp 2 fun x => φ (x, a)) := by
      ext j
      simp only [hv, PiLp.toLp_apply, app_liftA']
      rfl
    rw [this]
    exact Submodule.mem_map_of_mem (hφ a)
  exact KDistinctLB.lemma_3_12 P hP A T γ δ hγ u v huv hδ hvac
