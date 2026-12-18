-- Prove2me | solution 1 for RenyiGapFreeGirth.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:06:54.924913+00:00
-- url     : https://prove2.me/submissions/bd120235-dd97-4dc5-ad04-126633deaadf

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel
import Theorems.hex_08.hex_95.Thm_RenyiGapFreeGirth_proposition_4_1
import Theorems.hex_d8.hex_ae.Thm_RenyiGapFreeGirth_proposition_4_3
import Theorems.hex_12.hex_53.Thm_RenyiGapFreeGirth_lemma_4_4
import Theorems.hex_87.hex_34.Thm_RenyiGapFreeGirth_lemma_4_5
import Theorems.hex_7f.hex_63.Thm_RenyiGapFreeGirth_lemma_4_6
import Theorems.hex_87.hex_15.Thm_RenyiGapFreeGirth_display_68_69

open Matrix
open scoped ComplexOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

open RenyiGapFreeGirth

namespace T47

/-! ### Monotonicity of Rényi entropies in the order -/

section Mono
variable {X : Type*} [Fintype X]

lemma jensen_log (w y : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hy : ∀ i, w i ≠ 0 → 0 < y i) :
    ∑ i, w i * Real.log (y i) ≤ Real.log (∑ i, w i * y i) := by
  set T := ∑ i, w i * y i with hTdef
  have hnn : ∀ j, 0 ≤ w j * y j := by
    intro j
    rcases eq_or_ne (w j) 0 with h | h
    · simp [h]
    · exact (mul_pos (lt_of_le_of_ne (hw j) (Ne.symm h)) (hy j h)).le
  have hT : 0 < T := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at hw1
    have : 0 < w i * y i := mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi)) (hy i hi)
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  have key : ∀ i, w i * Real.log (y i) - w i * Real.log T ≤ w i * (y i / T - 1) := by
    intro i
    rcases eq_or_ne (w i) 0 with h | h
    · simp [h]
    · rw [← mul_sub, ← Real.log_div (hy i h).ne' hT.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hy i h) hT)) (hw i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul] at hsum
  have h0 : ∑ i, w i * (y i / T - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    rw [show ∑ i, w i * (y i / T) = (∑ i, w i * y i) / T by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)]
    rw [← hTdef, div_self hT.ne']; ring
  linarith

/-- `(1 - t) H₁ ≤ log ∑ lᵢ^t` (Jensen). -/
lemma shannon_le_log (l : X → ℝ) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (t : ℝ) (ht : 0 < t) :
    (1 - t) * ∑ i, Real.negMulLog (l i) ≤ Real.log (∑ i, l i ^ t) := by
  have h := jensen_log l (fun i => l i ^ (t - 1)) hl hl1
    (fun i hi => Real.rpow_pos_of_pos (lt_of_le_of_ne (hl i) (Ne.symm hi)) _)
  have e1 : ∑ i, l i * Real.log (l i ^ (t - 1)) = (1 - t) * ∑ i, Real.negMulLog (l i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases eq_or_lt_of_le (hl i) with h0 | h0
    · rw [← h0]; simp
    · rw [Real.log_rpow h0, Real.negMulLog]; ring
  have e2 : ∑ i, l i * l i ^ (t - 1) = ∑ i, l i ^ t := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases eq_or_lt_of_le (hl i) with h0 | h0
    · rw [← h0, Real.zero_rpow ht.ne']; simp
    · rw [← Real.rpow_one_add' h0.le (by linarith)]; congr 1; ring
  rw [e1, e2] at h
  exact h

/-- Hölder interpolation for `θ < p < 1`. -/
lemma sum_rpow_interp (l : X → ℝ) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (θ p : ℝ)
    (hθ : 0 < θ) (hθp : θ < p) (hp1 : p < 1) :
    Real.log (∑ i, l i ^ p) ≤ ((1 - p) / (1 - θ)) * Real.log (∑ i, l i ^ θ) := by
  set s := (p - θ) / (1 - θ) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have h1θ : 1 - θ ≠ 0 := by intro h; linarith
  have h1s : 1 - s ≠ 0 := by intro h; linarith
  have hpq : (1 - s)⁻¹.HolderConjugate s⁻¹ :=
    Real.HolderConjugate.inv_inv (by linarith) hs0 (by ring)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => l i ^ (θ * (1 - s))) (g := fun i => l i ^ s) hpq
    (fun i _ => Real.rpow_nonneg (hl i) _) (fun i _ => Real.rpow_nonneg (hl i) _)
  have e1 : ∀ i, l i ^ (θ * (1 - s)) * l i ^ s = l i ^ p := by
    intro i
    rw [← Real.rpow_add' (hl i) (by nlinarith)]
    congr 1
    rw [hs]; field_simp; ring
  have e2 : ∀ i, (l i ^ (θ * (1 - s))) ^ (1 - s)⁻¹ = l i ^ θ := by
    intro i
    rw [← Real.rpow_mul (hl i)]
    congr 1
    field_simp
  have e3 : ∀ i, (l i ^ s) ^ s⁻¹ = l i := by
    intro i
    rw [← Real.rpow_mul (hl i), mul_inv_cancel₀ hs0.ne', Real.rpow_one]
  simp only [e1, e2, e3, hl1, Real.one_rpow, mul_one, one_div, inv_inv] at hH
  have hSθ : 0 < ∑ i, l i ^ θ := by
    obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
      by_contra h; push_neg at h; simp [h] at hl1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_of_le_of_ne (hl i) (Ne.symm hi)) θ)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hl j) θ) (Finset.mem_univ i))
  have hSp : 0 < ∑ i, l i ^ p := by
    obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
      by_contra h; push_neg at h; simp [h] at hl1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (lt_of_le_of_ne (hl i) (Ne.symm hi)) p)
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hl j) p) (Finset.mem_univ i))
  have h2 := Real.log_le_log hSp hH
  rw [Real.log_rpow hSθ] at h2
  have e4 : 1 - s = (1 - p) / (1 - θ) := by
    rw [hs]; field_simp; ring
  rw [e4] at h2
  exact h2

/-- `H_p ≤ H_θ` for `0 < θ < 1`, `θ ≤ p`. -/
lemma renyiVec_mono (l : X → ℝ) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (θ p : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hθp : θ ≤ p) :
    renyiVec (p : WithTop ℝ) l ≤ renyiVec (θ : WithTop ℝ) l := by
  have hθ' : θ ≠ 1 := by linarith
  show (if p = 1 then ∑ i, Real.negMulLog (l i) else (1 - p)⁻¹ * Real.log (∑ i, l i ^ p)) ≤
    (if θ = 1 then ∑ i, Real.negMulLog (l i) else (1 - θ)⁻¹ * Real.log (∑ i, l i ^ θ))
  rw [if_neg hθ']
  have hJθ := shannon_le_log l hl hl1 θ hθ
  have hHθ : ∑ i, Real.negMulLog (l i) ≤ (1 - θ)⁻¹ * Real.log (∑ i, l i ^ θ) := by
    rw [le_inv_mul_iff₀ (by linarith)]; exact hJθ
  by_cases hp1 : p = 1
  · rw [if_pos hp1]; exact hHθ
  · rw [if_neg hp1]
    rcases lt_or_gt_of_ne hp1 with hp | hp
    · rcases eq_or_lt_of_le hθp with h | h
      · rw [h]
      · have := sum_rpow_interp l hl hl1 θ p hθ h hp
        have h1p : 0 < 1 - p := by linarith
        calc (1 - p)⁻¹ * Real.log (∑ i, l i ^ p)
            ≤ (1 - p)⁻¹ * (((1 - p) / (1 - θ)) * Real.log (∑ i, l i ^ θ)) :=
              mul_le_mul_of_nonneg_left this (inv_nonneg.mpr h1p.le)
          _ = (1 - θ)⁻¹ * Real.log (∑ i, l i ^ θ) := by
              field_simp
    · have hJp := shannon_le_log l hl hl1 p (by linarith)
      have : (1 - p)⁻¹ * Real.log (∑ i, l i ^ p) ≤ ∑ i, Real.negMulLog (l i) := by
        have h1p : 1 - p < 0 := by linarith
        rw [inv_mul_eq_div, div_le_iff_of_neg h1p]
        linarith
      linarith

end Mono

/-! ### Entries of `Z_F` -/

section Z
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma trace_mul_single_mul (A B : Matrix ι ι ℂ) (i j : ι) :
    (A * Matrix.single i j (1 : ℂ) * B).trace = (B * A) j i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_single]
  simp

lemma toC_apply (M : Matrix ι ι ℝ) (i j : ι) : toC M i j = ((M i j : ℝ) : ℂ) := rfl

lemma toC_mul' (A B : Matrix ι ι ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma toC_one' : toC (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)

lemma toC_sub' (A B : Matrix ι ι ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

lemma toC_conjTranspose' (A : Matrix ι ι ℝ) : (toC A)ᴴ = toC Aᵀ := by
  ext i j; simp [toC, conjTranspose_apply, transpose_apply]

/-- `Φ_F(E_ij)` entrywise. -/
lemma chan_single (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (i j : ι) (s t : κ) :
    chanForm W F (Matrix.single i j (1 : ℂ)) s t =
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) +
        if s = t then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0 : ℝ) : ℂ) := by
  unfold chanForm
  rw [show toC (W s) * toC F * Matrix.single i j (1 : ℂ) * toC F *
      (toC (W t))ᴴ = (toC (W s) * toC F) * Matrix.single i j (1 : ℂ) * (toC F * (toC (W t))ᴴ) by
    simp only [Matrix.mul_assoc]]
  rw [trace_mul_single_mul, show (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) =
      (1 - toC F * toC F) * Matrix.single i j (1 : ℂ) * 1 by rw [Matrix.mul_one]]
  rw [trace_mul_single_mul, Matrix.one_mul]
  have e1 : toC F * (toC (W t))ᴴ * (toC (W s) * toC F) = toC (F * (W t)ᵀ * W s * F) := by
    rw [toC_conjTranspose', toC_mul', toC_mul', toC_mul']; simp only [Matrix.mul_assoc]
  have e2 : (1 - toC F * toC F) = toC (1 - F * F) := by rw [toC_sub', toC_one', toC_mul']
  rw [e1, e2, toC_apply, toC_apply]
  split_ifs <;> push_cast <;> ring

/-- `Z_F` entrywise, as a double sum. -/
lemma Zout_apply (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (a a' b b' : κ) :
    Zout W F (a, a') (b, b') = ((((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j,
      ((((Fintype.card κ : ℝ))⁻¹ * ((F * (W b)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
        if a = b then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0) *
      (((Fintype.card κ : ℝ))⁻¹ * ((F * (W b')ᵀ * W a' * F : Matrix ι ι ℝ) j i) +
        if a' = b' then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0)) :
      ℝ) : ℂ) := by
  unfold Zout tensorSq bell
  simp only [Fintype.sum_prod_type, chan_single]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp only [and_self, if_true]
      ring
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun j' _ => ?_))
    simp [Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dsum (M N : Matrix ι ι ℝ) : ∑ i, ∑ j, M j i * N j i = (M * Nᵀ).trace := by
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma dsum4 (p q r s : ℝ) (M N M' N' : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (p * M j i + q * N j i) * (r * M' j i + s * N' j i) =
      p * r * (M * M'ᵀ).trace + p * s * (M * N'ᵀ).trace + q * r * (N * M'ᵀ).trace +
        q * s * (N * N'ᵀ).trace := by
  rw [← dsum, ← dsum, ← dsum, ← dsum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

end Z

/-! ### Spectral bookkeeping -/

section Spec
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma eig_multiset_of_charpoly {A : Matrix X X ℂ} (hA : A.IsHermitian) (d : X → ℝ)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have h1 := hA.charpoly_eq
  have e1 := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val)
  have e2 := Polynomial.roots_multiset_prod_X_sub_C
    (Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val)
  have h3 : Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [← e1, ← e2]
    congr 1
    simp only [Multiset.map_map, Function.comp_def]
    have k1 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ))
        Finset.univ.val).prod = A.charpoly := by rw [h1]; rfl
    have k2 : (Multiset.map (fun i => Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ))
        Finset.univ.val).prod = A.charpoly := by rw [h]; rfl
    rw [k1, k2]
  have h4 := congrArg (Multiset.map Complex.re) h3
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h4
  exact h4

lemma eig_multiset_reindex {A : Matrix X X ℂ} (hA : A.IsHermitian) (e : X ≃ Y)
    (hB : (Matrix.reindex e e A).IsHermitian) :
    Multiset.map hB.eigenvalues Finset.univ.val = Multiset.map hA.eigenvalues Finset.univ.val := by
  have h := hA.charpoly_eq
  have h2 : (Matrix.reindex e e A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues (e.symm i) : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_reindex, h]
    exact (Equiv.prod_comp e.symm (fun i => Polynomial.X - Polynomial.C
      ((hA.eigenvalues i : ℝ) : ℂ))).symm
  rw [eig_multiset_of_charpoly hB _ h2]
  rw [show (fun i => hA.eigenvalues (e.symm i)) = hA.eigenvalues ∘ e.symm from rfl,
    ← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma exists_perm_of_map_eq {n : ℕ} (f g : Fin n → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin n ≃ Fin n, f = g ∘ e := by
  have h1 : List.Perm (List.ofFn f) (List.ofFn g) := by
    rw [Fin.univ_val_map, Fin.univ_val_map] at h
    exact Multiset.coe_eq_coe.mp h
  have hf := Tuple.monotone_sort f
  have hg := Tuple.monotone_sort g
  have hperm : List.Perm (List.ofFn (f ∘ Tuple.sort f)) (List.ofFn (g ∘ Tuple.sort g)) :=
    ((Tuple.sort f).ofFn_comp_perm f).trans (h1.trans ((Tuple.sort g).ofFn_comp_perm g).symm)
  have heq : f ∘ Tuple.sort f = g ∘ Tuple.sort g :=
    List.ofFn_injective (hperm.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), ?_⟩
  funext i
  have := congrFun heq ((Tuple.sort f).symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact this

end Spec

/-! ### `Z_F` is a state -/

section State
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma sum4_comm {α β γ' δ : Type*} [Fintype α] [Fintype β] [Fintype γ'] [Fintype δ]
    (f : α → β → γ' → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- Kraus coefficients of `Φ_F`. -/
def phi (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) {r : ℕ} (v : Fin r → ι → ℝ) :
    (ι ⊕ (Fin r × κ)) → κ → ι → ℝ
  | Sum.inl p => fun s i => (W s * F) p i
  | Sum.inr qc => fun s i => if s = qc.2 then v qc.1 i else 0

lemma phi_sum (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) {r : ℕ}
    (v : Fin r → ι → ℝ) (hv : 1 - F * F = ∑ q, vecMulVec (v q) (v q)) (s t : κ) (i j : ι) :
    ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) + (if s = t then (1 - F * F : Matrix ι ι ℝ) j i
      else 0) = ∑ m, phi W F v m s i * phi W F v m t j := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [phi]
  congr 1
  · have : (F * (W t)ᵀ * W s * F) j i = ((W t * F)ᵀ * (W s * F)) j i := by
      rw [transpose_mul, hFs]; simp only [Matrix.mul_assoc]
    rw [this, mul_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [transpose_apply, mul_comm]
  · rw [hv]
    simp only [Matrix.sum_apply, vecMulVec_apply]
    split_ifs with hst
    · subst hst
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_eq_single s]
      · simp [mul_comm]
      · intro c _ hc; simp [Ne.symm hc]
      · simp
    · symm
      refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun c _ => ?_))
      by_cases h1 : s = c
      · subst h1; simp [hst, show ¬ t = s from fun h => hst h.symm]
      · simp [h1]

/-- The Gram factor of `Z_F`. -/
def Bz (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) {r : ℕ} (v : Fin r → ι → ℝ) :
    Matrix ((ι ⊕ (Fin r × κ)) × (ι ⊕ (Fin r × κ))) (κ × κ) ℝ :=
  fun mm x => ∑ i, phi W F v mm.1 x.1 i * phi W F v mm.2 x.2 i

lemma Zout_gram (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) {r : ℕ}
    (v : Fin r → ι → ℝ) (hv : 1 - F * F = ∑ q, vecMulVec (v q) (v q)) :
    Zout W F = toC ((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2) •
      ((Bz W F v)ᵀ * Bz W F v)) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  have hR : (toC ((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2) •
      ((Bz W F v)ᵀ * Bz W F v))) (a, a') (b, b') =
      (((((Fintype.card ι : ℝ))⁻¹ * (((Fintype.card κ : ℝ))⁻¹) ^ 2) *
        ∑ mm, Bz W F v mm (a, a') * Bz W F v mm (b, b') : ℝ) : ℂ) := by
    simp only [toC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, transpose_apply]
  rw [Zout_apply, hR]
  congr 1
  simp only [Bz]
  have hfac : ∀ s t : κ, ∀ i j : ι, (((Fintype.card κ : ℝ))⁻¹ *
      ((F * (W t)ᵀ * W s * F : Matrix ι ι ℝ) j i) +
      if s = t then ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) else 0) =
      ((Fintype.card κ : ℝ))⁻¹ * ∑ m, phi W F v m s i * phi W F v m t j := by
    intro s t i j
    rw [← phi_sum W F hFs v hv s t i j]
    split_ifs <;> ring
  simp only [hfac]
  have key : ∑ i, ∑ j, (∑ m, phi W F v m a i * phi W F v m b j) *
      (∑ m', phi W F v m' a' i * phi W F v m' b' j) =
      ∑ mm : (ι ⊕ (Fin r × κ)) × (ι ⊕ (Fin r × κ)),
        (∑ i, phi W F v mm.1 a i * phi W F v mm.2 a' i) *
        (∑ j, phi W F v mm.1 b j * phi W F v mm.2 b' j) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul_sum]
    rw [sum4_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ =>
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))))
  rw [show (∑ i, ∑ j, (((Fintype.card κ : ℝ))⁻¹ * ∑ m, phi W F v m a i * phi W F v m b j) *
      (((Fintype.card κ : ℝ))⁻¹ * ∑ m', phi W F v m' a' i * phi W F v m' b' j)) =
      (((Fintype.card κ : ℝ))⁻¹) ^ 2 * ∑ i, ∑ j, (∑ m, phi W F v m a i * phi W F v m b j) *
      (∑ m', phi W F v m' a' i * phi W F v m' b' j) by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [← Finset.mul_sum]
    ring, key]
  ring

lemma Zout_trace (W : κ → Matrix ι ι ℝ) (hW : ∀ s, (W s)ᵀ * W s = 1) (F : Matrix ι ι ℝ)
    [Nonempty ι] [Nonempty κ] : (Zout W F).trace = 1 := by
  have hdiag : ∀ i j : ι, ∑ a : κ, (((Fintype.card κ : ℝ))⁻¹ *
      ((F * (W a)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
      ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i)) =
      if j = i then 1 else 0 := by
    intro i j
    have e : ∀ a : κ, (F * (W a)ᵀ * W a * F : Matrix ι ι ℝ) = F * F := by
      intro a; rw [Matrix.mul_assoc F, hW a, Matrix.mul_one]
    simp only [e, ← mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, mul_inv_cancel₀ hκ, one_mul, ← Matrix.add_apply, add_sub_cancel,
      one_apply]
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diag, Zout_apply]
  rw [← Complex.ofReal_one]
  simp only [← Complex.ofReal_sum]
  congr 1
  simp only [if_true]
  set Φ : κ → ι → ι → ℝ := fun a i j => ((Fintype.card κ : ℝ))⁻¹ *
      ((F * (W a)ᵀ * W a * F : Matrix ι ι ℝ) j i) +
      ((Fintype.card κ : ℝ))⁻¹ * ((1 - F * F : Matrix ι ι ℝ) j i) with hΦ
  have e1 : ∑ a, ∑ a', ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j, Φ a i j * Φ a' i j =
      ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j, (∑ a, Φ a i j) * (∑ a', Φ a' i j) := by
    rw [show (∑ a, ∑ a', ((Fintype.card ι : ℝ))⁻¹ * ∑ i, ∑ j, Φ a i j * Φ a' i j) =
        ∑ a, ∑ a', ∑ i, ∑ j, ((Fintype.card ι : ℝ))⁻¹ * (Φ a i j * Φ a' i j) by
      simp only [Finset.mul_sum]]
    rw [sum4_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  rw [e1]
  have hd : ∀ i j, ∑ a, Φ a i j = if j = i then 1 else 0 := fun i j => hdiag i j
  simp only [hd]
  have e2 : ∑ i : ι, ∑ j : ι, (if j = i then (1 : ℝ) else 0) * (if j = i then 1 else 0) =
      Fintype.card ι := by
    simp only [mul_ite, mul_one, mul_zero, ite_self]
    simp [Finset.sum_ite_eq']
  rw [e2]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq κ] in
lemma one_sub_sq_posSemidef (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef)
    (hF1 : (1 - F).PosSemidef) : (1 - F * F).PosSemidef := by
  have hFh : Fᴴ = F := by rw [conjTranspose_eq_transpose_of_trivial, hFs]
  have h1h : (1 - F)ᴴ = 1 - F := by rw [conjTranspose_sub, conjTranspose_one, hFh]
  have h1 : ((1 - F)ᴴ * F * (1 - F)).PosSemidef := hF0.conjTranspose_mul_mul_same (1 - F)
  have h2 : (Fᴴ * (1 - F) * F).PosSemidef := hF1.conjTranspose_mul_mul_same F
  rw [hFh] at h2; rw [h1h] at h1
  have : 1 - F * F = (1 - F) + ((1 - F) * F * (1 - F) + F * (1 - F) * F) := by noncomm_ring
  rw [this]
  exact hF1.add (h1.add h2)

lemma toC_posSemidef' {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosSemidef) : (toC A).PosSemidef := by
  obtain ⟨k, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have : toC A = ∑ j, vecMulVec (fun i => ((w j i : ℝ) : ℂ))
      (star (fun i => ((w j i : ℝ) : ℂ))) := by
    rw [hw]; ext i i'
    simp [toC, vecMulVec_apply, Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ (fun j _ => posSemidef_vecMulVec_self_star _)

lemma posSemidef_transpose_mul_self' {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (B : Matrix m p ℝ) : (Bᵀ * B).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self B
  rwa [conjTranspose_eq_transpose_of_trivial] at this


lemma Zout_state (W : κ → Matrix ι ι ℝ) (hW : ∀ s, (W s)ᵀ * W s = 1) (F : Matrix ι ι ℝ)
    (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef) [Nonempty ι] [Nonempty κ] :
    IsState (Zout W F) := by
  have hE := one_sub_sq_posSemidef F hFs hF0 hF1
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hE
  have hv' : 1 - F * F = ∑ q, vecMulVec (v q) (v q) := by simpa using hv
  refine ⟨?_, Zout_trace W hW F⟩
  rw [Zout_gram W F hFs v hv']
  apply toC_posSemidef'
  exact (posSemidef_transpose_mul_self' _).smul (by positivity)

end State

/-! ### Reindexing -/

lemma spec_eq {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (hA : A.IsHermitian) :
    spec A = hA.eigenvalues := by
  unfold spec; rw [dif_pos hA]

section Reindex
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma isState_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (h : IsState M) :
    IsState (Matrix.reindex e e M) := by
  refine ⟨(Matrix.posSemidef_submatrix_equiv e.symm).mpr h.1, ?_⟩
  rw [← h.2]
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x => M x x)

lemma eig_congr {A B : Matrix X X ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues := by
  subst hAB; rfl

lemma traceNorm_reindex (e : X ≃ Y) (A : Matrix X X ℂ) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hmat : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    simp only [Matrix.reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have hB : (Matrix.reindex e e (Aᴴ * A)).IsHermitian := by
    rw [← hmat]; exact isHermitian_conjTranspose_mul_self _
  have h1 : sqSing (Matrix.reindex e e A) = hB.eigenvalues :=
    eig_congr hmat (isHermitian_conjTranspose_mul_self _) hB
  have h2 := eig_multiset_reindex (isHermitian_conjTranspose_mul_self A) e hB
  unfold traceNorm
  rw [h1]
  have e1 : ∑ j, Real.sqrt (hB.eigenvalues j) =
      (Multiset.map Real.sqrt (Multiset.map hB.eigenvalues Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  have e2 : ∑ j, Real.sqrt (sqSing A j) =
      (Multiset.map Real.sqrt (Multiset.map (sqSing A) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h2]
  rfl

lemma spec_multiset_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    Multiset.map (spec (Matrix.reindex e e M)) Finset.univ.val =
      Multiset.map (spec M) Finset.univ.val := by
  have hB : (Matrix.reindex e e M).IsHermitian := by
    simp only [Matrix.reindex_apply]; exact hM.submatrix e.symm
  rw [spec_eq hB, spec_eq hM]
  exact eig_multiset_reindex hM e hB

lemma renyi1_reindex (e : X ≃ Y) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    renyi ((1 : ℝ) : WithTop ℝ) (Matrix.reindex e e M) = renyi ((1 : ℝ) : WithTop ℝ) M := by
  have h := spec_multiset_reindex e hM
  show (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec (Matrix.reindex e e M) i)
      else (1 - 1)⁻¹ * Real.log (∑ i, spec (Matrix.reindex e e M) i ^ (1 : ℝ))) =
    (if (1 : ℝ) = 1 then ∑ i, Real.negMulLog (spec M i)
      else (1 - 1)⁻¹ * Real.log (∑ i, spec M i ^ (1 : ℝ)))
  rw [if_pos rfl, if_pos rfl]
  have e1 : ∑ i, Real.negMulLog (spec (Matrix.reindex e e M) i) =
      (Multiset.map Real.negMulLog (Multiset.map (spec (Matrix.reindex e e M))
        Finset.univ.val)).sum := by rw [Multiset.map_map]; rfl
  have e2 : ∑ i, Real.negMulLog (spec M i) =
      (Multiset.map Real.negMulLog (Multiset.map (spec M) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h]

end Reindex

section TS
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma topSum_set_finite (y : ι → ℝ) (j : ℕ) :
    ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = j}).Finite :=
  Set.Finite.image _ (Set.toFinite _)

lemma le_topSum (y : ι → ℝ) {j : ℕ} (s : Finset ι) (hs : s.card = j) :
    ∑ i ∈ s, y i ≤ topSum y j :=
  le_csSup (topSum_set_finite y j).bddAbove ⟨s, hs, rfl⟩

lemma topSum_set_nonempty (y : ι → ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = j}).Nonempty := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := j)
    (by simpa using hj)
  exact ⟨_, s, hs, rfl⟩

lemma exists_topSum (y : ι → ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = j ∧ topSum y j = ∑ i ∈ s, y i := by
  obtain ⟨s, hs, he⟩ := (topSum_set_nonempty y hj).csSup_mem (topSum_set_finite y j)
  exact ⟨s, hs, he.symm⟩

lemma topSum_le {y : ι → ℝ} {j : ℕ} (hj : j ≤ Fintype.card ι) {c : ℝ}
    (h : ∀ s : Finset ι, s.card = j → ∑ i ∈ s, y i ≤ c) : topSum y j ≤ c := by
  obtain ⟨s, hs, he⟩ := exists_topSum y hj
  rw [he]; exact h s hs

lemma topSum_perm (y : ι → ℝ) (e : ι ≃ ι) (j : ℕ) : topSum (y ∘ e) j = topSum y j := by
  unfold topSum
  congr 1
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map e.toEmbedding, by simpa using hs, ?_⟩
    simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.map e.symm.toEmbedding, by simpa using ht, ?_⟩
    simp

lemma topSum_card (y : ι → ℝ) : topSum y (Fintype.card ι) = ∑ i, y i := by
  unfold topSum
  have : ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = Fintype.card ι}) = {∑ i, y i} := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.card_eq_iff_eq_univ] at hs
      rw [hs]
    · rintro rfl
      exact ⟨Finset.univ, Finset.card_univ, rfl⟩
  rw [this, csSup_singleton]

lemma topSum_zero (y : ι → ℝ) : topSum y 0 = 0 := by
  unfold topSum
  have : ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = 0}) = {0} := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.card_eq_zero]
    constructor
    · rintro ⟨s, rfl, rfl⟩; simp
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
  rw [this, csSup_singleton]

lemma topSum_one [Nonempty ι] (y : ι → ℝ) : topSum y 1 = ⨆ i, y i := by
  unfold topSum
  have : ((fun s : Finset ι => ∑ i ∈ s, y i) '' {s | s.card = 1}) = Set.range y := by
    ext v
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range, Finset.card_eq_one]
    constructor
    · rintro ⟨s, ⟨a, rfl⟩, rfl⟩; exact ⟨a, by simp⟩
    · rintro ⟨a, rfl⟩; exact ⟨{a}, ⟨a, rfl⟩, by simp⟩
  rw [this]; rfl

end TS

section Anti
variable {b : ℕ}

lemma card_filter_lt (j : ℕ) (hj : j ≤ b) :
    (Finset.univ.filter (fun i : Fin b => i.val < j)).card = j := by
  have : (Finset.univ.filter (fun i : Fin b => i.val < j)).map Fin.valEmbedding =
      Finset.range j := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; exact ⟨⟨v, by omega⟩, hv, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

lemma sum_le_sum_of_le_card {α : Type*} [DecidableEq α] (y : α → ℝ) (A B : Finset α)
    (hc : A.card = B.card) (h : ∀ a ∈ A, ∀ c ∈ B, y a ≤ y c) :
    ∑ a ∈ A, y a ≤ ∑ c ∈ B, y c := by
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · have hA : A = ∅ := Finset.card_eq_zero.mp h0
    have hB : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA hB; simp
  · have key : 0 ≤ ∑ a ∈ A, ∑ c ∈ B, (y c - y a) :=
      Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun c hc => sub_nonneg.mpr (h a ha c hc)))
    have e1 : ∑ a ∈ A, ∑ c ∈ B, (y c - y a) =
        (A.card : ℝ) * ∑ c ∈ B, y c - (B.card : ℝ) * ∑ a ∈ A, y a := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [e1, hc] at key
    have hB : (0 : ℝ) < B.card := by exact_mod_cast (hc ▸ h0)
    nlinarith

lemma sum_split {α : Type*} [DecidableEq α] (f : α → ℝ) (s t : Finset α) :
    ∑ i ∈ s, f i = ∑ i ∈ s ∩ t, f i + ∑ i ∈ s \ t, f i := by
  rw [add_comm, ← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ t ⊆ s),
    Finset.sdiff_inter_self_left]

/-- For a decreasing vector, `topSum` is the prefix sum. -/
lemma topSum_antitone (y : Fin b → ℝ) (hy : Antitone y) (j : ℕ) (hj : j ≤ b) :
    topSum y j = ∑ i ∈ Finset.univ.filter (fun i : Fin b => i.val < j), y i := by
  set s0 := Finset.univ.filter (fun i : Fin b => i.val < j) with hs0
  have hs0c : s0.card = j := card_filter_lt j hj
  apply le_antisymm
  · apply topSum_le (by simpa using hj)
    intro s hs
    rw [sum_split y s s0, sum_split y s0 s, Finset.inter_comm s0 s]
    apply add_le_add le_rfl
    apply sum_le_sum_of_le_card
    · have h1 := Finset.card_sdiff_add_card_inter s s0
      have h2 := Finset.card_sdiff_add_card_inter s0 s
      rw [Finset.inter_comm] at h2
      omega
    · intro a ha c hc
      simp only [Finset.mem_sdiff, hs0, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at ha hc
      apply hy
      show c ≤ a
      rw [Fin.le_def]; omega
  · exact le_topSum y s0 hs0c

end Anti

section Rearr
/-- A decreasing rearrangement. -/
lemma exists_antitone_perm {b : ℕ} (l : Fin b → ℝ) :
    ∃ e : Fin b ≃ Fin b, Antitone (l ∘ e) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort l), ?_⟩
  intro i i' hii'
  have hm := Tuple.monotone_sort l
  have : Fin.revPerm i' ≤ Fin.revPerm i := by
    simp only [Fin.revPerm_apply]; exact Fin.rev_le_rev.mpr hii'
  exact hm this

end Rearr

/-! ### Invariance of Rényi entropies -/

section RI
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma iSup_eq_of_multiset [Nonempty X] [Nonempty Y] {f : X → ℝ} {g : Y → ℝ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ⨆ x, f x = ⨆ y, g y := by
  apply le_antisymm
  · apply ciSup_le
    intro x
    have hx : f x ∈ Multiset.map g Finset.univ.val := by
      rw [← h]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val x)
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hx
    rw [← hy]; exact le_ciSup (Set.finite_range _).bddAbove y
  · apply ciSup_le
    intro y
    have hy : g y ∈ Multiset.map f Finset.univ.val := by
      rw [h]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val y)
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.mp hy
    rw [← hx]; exact le_ciSup (Set.finite_range _).bddAbove x

lemma sum_eq_of_multiset {f : X → ℝ} {g : Y → ℝ} (φ : ℝ → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∑ x, φ (f x) = ∑ y, φ (g y) := by
  have e1 : ∑ x, φ (f x) = (Multiset.map φ (Multiset.map f Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  have e2 : ∑ y, φ (g y) = (Multiset.map φ (Multiset.map g Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [e1, e2, h]

lemma renyiVec_eq_of_multiset [Nonempty X] [Nonempty Y] {f : X → ℝ} {g : Y → ℝ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) (p : WithTop ℝ) :
    renyiVec p f = renyiVec p g := by
  cases p with
  | top =>
    show -Real.log (⨆ i, f i) = -Real.log (⨆ i, g i)
    rw [iSup_eq_of_multiset h]
  | coe q =>
    show (if q = 1 then ∑ i, Real.negMulLog (f i) else (1 - q)⁻¹ * Real.log (∑ i, f i ^ q)) =
      (if q = 1 then ∑ i, Real.negMulLog (g i) else (1 - q)⁻¹ * Real.log (∑ i, g i ^ q))
    rw [sum_eq_of_multiset Real.negMulLog h, sum_eq_of_multiset (fun t => t ^ q) h]

end RI

/-! ### The comparison vector `w` -/

section W
variable {k γ : ℕ}

lemma wProf_nonneg (i : Fin (Kof k γ * Kof k γ)) : 0 ≤ wProf k γ i := by
  unfold wProf; split_ifs <;> positivity

lemma wProf_le (hK : (2 : ℝ) ≤ Kof k γ) (i : Fin (Kof k γ * Kof k γ)) :
    wProf k γ i ≤ 1 / (Kof k γ : ℝ) := by
  have hKp : (0 : ℝ) < Kof k γ := by linarith
  unfold wProf
  split_ifs
  · exact le_rfl
  · rw [div_le_div_iff₀ (by positivity) hKp]; nlinarith
  · positivity

lemma wProf_zero (h0 : 0 < Kof k γ * Kof k γ) : wProf k γ ⟨0, h0⟩ = 1 / (Kof k γ : ℝ) := by
  unfold wProf; simp

lemma wProf_last (hK : 2 ≤ Kof k γ) (h0 : 0 < Kof k γ * Kof k γ) :
    wProf k γ ⟨Kof k γ * Kof k γ - 1, by omega⟩ = 0 := by
  unfold wProf
  simp only
  have h1 : Kof k γ * Kof k γ - Kof k γ < Kof k γ * Kof k γ - 1 := by
    have : 2 * Kof k γ ≤ Kof k γ * Kof k γ := Nat.mul_le_mul_right _ hK
    omega
  rw [if_neg (by omega), if_neg (by omega)]

end W

/-! ### Additivity under tensor powers -/

section Add
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma sum_vecPow_rpow (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℕ) (q : ℝ) :
    ∑ j, vecPow w r j ^ q = (∑ i, w i ^ q) ^ r := by
  unfold vecPow
  have e : ∀ j : Fin r → I, (∏ b, w (j b)) ^ q = ∏ b, w (j b) ^ q := by
    intro j
    exact (Real.finset_prod_rpow _ _ (fun b _ => hw (j b)) q).symm
  simp only [e]
  rw [show (∑ i, w i ^ q) ^ r = ∏ _b : Fin r, ∑ i, w i ^ q by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma renyiVec_vecPow (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (r : ℕ) (q : ℝ) (hq : q ≠ 1)
    (hpos : 0 < ∑ i, w i ^ q) :
    renyiVec (q : WithTop ℝ) (vecPow w r) = r * renyiVec (q : WithTop ℝ) w := by
  show (if q = 1 then ∑ i, Real.negMulLog (vecPow w r i)
      else (1 - q)⁻¹ * Real.log (∑ i, vecPow w r i ^ q)) =
    r * (if q = 1 then ∑ i, Real.negMulLog (w i) else (1 - q)⁻¹ * Real.log (∑ i, w i ^ q))
  rw [if_neg hq, if_neg hq, sum_vecPow_rpow w hw r q, Real.log_pow]
  ring

end Add

/-! ### Numerical constants -/

section Num

lemma log_le_sub (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

lemma log_one_sub_ge (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) : -2 * z ≤ Real.log (1 - z) := by
  have h1 : 0 < 1 - z := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1
  have h2 : 1 - (1 - z)⁻¹ ≥ -2 * z := by
    rw [ge_iff_le, show 1 - (1 - z)⁻¹ = -z / (1 - z) by field_simp; ring]
    rw [le_div_iff₀ h1]
    nlinarith
  linarith

lemma log_four_thirds_ge : (0.2876764 : ℝ) ≤ Real.log (4 / 3) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num) 8
  rw [abs_le] at h
  have e : Real.log (1 - 1 / 4) = -Real.log (4 / 3) := by
    rw [show (1 : ℝ) - 1 / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [h.1]

lemma log_three_le : Real.log 3 ≤ 1.0986180 := by
  have h1 := log_four_thirds_ge
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = 2 * Real.log 2 - Real.log (4 / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast; ring
  rw [e]; linarith

lemma log_34_le : Real.log 34 ≤ 5 * Real.log 2 + 1 / 16 := by
  have e : Real.log 34 = 5 * Real.log 2 + Real.log (17 / 16) := by
    rw [show (34 : ℝ) = 2 ^ 5 * (17 / 16) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have h := log_le_sub (17 / 16) (by norm_num)
  rw [e]; linarith

end Num

section TSE
variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma topSum_equiv (y : ι → ℝ) (e : ι' ≃ ι) (j : ℕ) : topSum (y ∘ e) j = topSum y j := by
  unfold topSum
  congr 1
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map e.toEmbedding, by simpa using hs, ?_⟩
    simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.map e.symm.toEmbedding, by simpa using ht, ?_⟩
    simp

lemma exists_equiv_of_map_eq {n : ℕ} (f : Fin n → ℝ) (g : ι → ℝ) (E : Fin n ≃ ι)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin n ≃ ι, f = g ∘ e := by
  have h' : Multiset.map f Finset.univ.val = Multiset.map (g ∘ E) Finset.univ.val := by
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  obtain ⟨e, he⟩ := exists_perm_of_map_eq f (g ∘ E) h'
  exact ⟨e.trans E, by rw [he]; rfl⟩

end TSE

end T47

set_option maxHeartbeats 1000000 in
open T47 in
/-- **Theorem 4.7 (Uniform positive-order certificate)**, arXiv:2610.06533v1, p. 20.
Let `p₀ > 0`, `r ≥ 1`, `θ = min{p₀, 1/2}`. Suppose a real orthogonal representation
`π : G → O(n)` of (48) with (76) (`k = 2048`, `γ = 8`, `K = 2^15`, `D = K^r`) satisfies (62). Let `F`
be real symmetric with `0 ⪯ F ⪯ Iₙ`, and assume (54) with `C = C_r`, `B = B_r` (77). If some
`δ > 0` satisfies `(D + 1)τₙ(Iₙ − F²) ≤ δ`, `D²δ ≤ 2^{−16}`, `δ^θ ≤ 2^{−(r+16)}` (78), then
`inf_{p ∈ [p₀, ∞]} Δ_p(Φ_F; Ωₙ) ≥ r/2 + (16r − 1)/16384 > r/2` (79). -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r)
    (π : G 2048 8 r →* Matrix.orthogonalGroup ι ℝ)
    (h62 : FourLetter (fun x => (π x : Matrix ι ι ℝ)))
    (F : Matrix ι ι ℝ) (hFs : Fᵀ = F) (hF0 : F.PosSemidef) (hF1 : (1 - F).PosSemidef)
    (h54 : Compress (brOf π) F (Cr r) (Brr r))
    (δ : ℝ) (hδ : 0 < δ)
    (h78a : ((Fintype.card (Br 2048 8 r) : ℝ) + 1) * ntr (1 - F * F) ≤ δ)
    (h78b : (Fintype.card (Br 2048 8 r) : ℝ) ^ 2 * δ ≤ ((2 : ℝ) ^ 16)⁻¹)
    (h78c : δ ^ min p0 (1 / 2) ≤ ((2 : ℝ) ^ (r + 16))⁻¹) :
    (∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p →
        (r : ℝ) / 2 + (16 * r - 1) / 16384 ≤ gap (chanForm (brOf π) F) p) ∧
      (r : ℝ) / 2 < (r : ℝ) / 2 + (16 * r - 1) / 16384 := by
  classical
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨?_, by linarith⟩
  intro p hp
  -- basic facts
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := h62 1 (by intro l; simp [FreeGroup.norm_eq_zero.mpr rfl])
    simp [ntr, Fintype.card_eq_zero] at h1
  have hκ : Nonempty (Br 2048 8 r) := ⟨fun _ => (0, 0, false)⟩
  have hW : ∀ s, brOf π s ∈ Matrix.orthogonalGroup ι ℝ := fun s => (π (gs s)).2
  have hWW : ∀ s, (brOf π s)ᵀ * brOf π s = 1 :=
    fun s => (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp (hW s)
  set D := Fintype.card (Br 2048 8 r) with hDdef
  have hDv : D = 32768 ^ r := by
    rw [hDdef]; simp [Fintype.card_fun, Fintype.card_prod]
  have hDr : (D : ℝ) = (32768 : ℝ) ^ r := by rw [hDv]; push_cast; ring
  have hDpos : (0 : ℝ) < D := by rw [hDr]; positivity
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlog3 := log_three_le
  have hlog34 := log_34_le
  have hlogK : Real.log (32768 : ℝ) = 15 * Real.log 2 := by
    rw [show (32768 : ℝ) = 2 ^ 15 by norm_num, Real.log_pow]; push_cast; ring
  have hloga : Real.log ((32768 + 1000 : ℝ) / 32768) ≤ 1000 / 32768 := by
    have := log_le_sub ((32768 + 1000 : ℝ) / 32768) (by norm_num)
    linarith [show ((32768 + 1000 : ℝ) / 32768) - 1 = 1000 / 32768 by norm_num]
  have hloga0 : 0 ≤ Real.log ((32768 + 1000 : ℝ) / 32768) := Real.log_nonneg (by norm_num)
  -- Proposition 4.1
  have hBrr : (0 : ℝ) ≤ Brr r := by
    unfold Brr; have : (1 : ℝ) ≤ 34 ^ r := one_le_pow₀ (by norm_num); linarith
  obtain ⟨-, hHA, hHB, hHC⟩ := proposition_4_1 2048 8 r (by norm_num) (by norm_num) hr π F hFs
    hF0 hF1 (Cr r) (Brr r) (Real.sqrt_nonneg _) hBrr h54
  have hlogD : Real.log (D : ℝ) = r * (15 * Real.log 2) := by
    rw [hDr, Real.log_pow, hlogK]
  have ha0 : Real.log (1 + Cr r ^ 2 / (D : ℝ)) = r * Real.log ((32768 + 1000 : ℝ) / 32768) := by
    have hC2 : Cr r ^ 2 = (32768 + 1000 : ℝ) ^ r - 32768 ^ r := by
      unfold Cr Kmain
      rw [Real.sq_sqrt]
      have : (32768 : ℝ) ^ r ≤ (32768 + 1000) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      linarith
    rw [hC2, hDr, show (1 : ℝ) + ((32768 + 1000 : ℝ) ^ r - 32768 ^ r) / 32768 ^ r =
      ((32768 + 1000 : ℝ) / 32768) ^ r by
        rw [div_pow]; field_simp; ring, Real.log_pow]
  have hb0 : Real.log (1 + Brr r) = r * Real.log 34 := by
    unfold Brr; rw [show (1 : ℝ) + (34 ^ r - 1) = 34 ^ r by ring, Real.log_pow]
  -- the outputs and their reindexing
  have hZFs : IsState (Zout (brOf π) F) := Zout_state (brOf π) hWW F hFs hF0 hF1
  have hZ0s : IsState (Zout (brOf π) 1) := Zout_state (brOf π) hWW 1 (by simp)
    PosSemidef.one (by simpa using PosSemidef.zero)
  set b := D * D with hbdef
  have hcardX : Fintype.card (Br 2048 8 r × Br 2048 8 r) = b := by rw [Fintype.card_prod]
  set E := Fintype.equivFinOfCardEq hcardX with hE
  set ρ' := Matrix.reindex E E (Zout (brOf π) F) with hρ'
  set σ' := Matrix.reindex E E (Zout (brOf π) 1) with hσ'
  have hρ's := isState_reindex E hZFs
  have hσ's := isState_reindex E hZ0s
  have hb0' : 0 < b := by
    rw [hbdef, hDv]; positivity
  have hbr : (b : ℝ) = (32768 : ℝ) ^ r * 32768 ^ r := by rw [hbdef]; push_cast; rw [hDr]
  have h44 := lemma_4_4 (brOf π) hW F hFs hF0 hF1
  have htn : traceNorm (ρ' - σ') / 2 ≤ δ := by
    have : traceNorm (ρ' - σ') = traceNorm (Zout (brOf π) F - Zout (brOf π) 1) := by
      rw [← traceNorm_reindex E]; congr 1
    rw [this]; exact h44.trans h78a
  have hζ : (b : ℝ) * δ ≤ ((2 : ℝ) ^ 16)⁻¹ := by
    rw [hbdef]; push_cast; rw [← sq]; exact h78b
  have hδb : δ < 1 / (b : ℝ) := by
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb0'
    rw [lt_div_iff₀ hbpos]
    have : ((2 : ℝ) ^ 16)⁻¹ < 1 := by norm_num
    linarith [mul_comm (b : ℝ) δ]
  -- spectra
  have hZFh := hZFs.1.isHermitian
  have hρ'spec := spec_multiset_reindex E hZFh
  have hspecZF_nn : ∀ x, 0 ≤ spec (Zout (brOf π) F) x := by
    intro x; rw [spec_eq hZFh]; exact hZFs.1.eigenvalues_nonneg x
  have hspecZF_sum : ∑ x, spec (Zout (brOf π) F) x = 1 := by
    rw [spec_eq hZFh]
    have h := hZFh.trace_eq_sum_eigenvalues
    rw [hZFs.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    rw [h']
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp
  have hgapZ : ∀ p : WithTop ℝ, gap (chanForm (brOf π) F) p =
      2 * Hmin (chanForm (brOf π) F) p - renyi p (Zout (brOf π) F) := fun p => rfl
  have hrenyi_re : ∀ p : WithTop ℝ, renyi p (Zout (brOf π) F) = renyi p ρ' := by
    intro p
    have hne1 : Nonempty (Fin b) := ⟨⟨0, hb0'⟩⟩
    exact (renyiVec_eq_of_multiset hρ'spec p).symm
  have hm : (1 : ℝ) / 2 + 1 / 1024 ≤ 1 / 2 + 1 / 1024 := le_rfl
  -- the comparison vector `x`, a decreasing rearrangement of `w^{⊗r}`
  have hKof : Kof 2048 8 = 32768 := by norm_num [Kof]
  have hKofR : ((Kof 2048 8 : ℕ) : ℝ) = 32768 := by rw [hKof]; norm_num
  have hcardY : Fintype.card (Fin b) = Fintype.card (Fin r → Fin (Kof 2048 8 * Kof 2048 8)) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hbdef, hDv, hKof,
      ← mul_pow]
  set e1 : Fin b ≃ (Fin r → Fin (Kof 2048 8 * Kof 2048 8)) := Fintype.equivOfCardEq hcardY
    with he1
  set wv := vecPow (wProf 2048 8) r with hwv
  set vv := vecPow (vProf 2048 8) r with hvv
  obtain ⟨e2, he2⟩ := exists_antitone_perm (wv ∘ e1)
  set x : Fin b → ℝ := (wv ∘ e1) ∘ e2 with hx
  have hd68 := display_68_69 2048 8 (by norm_num) (by norm_num)
  have hmajwv : Majorized wv vv := hd68.2.1 r hr
  have h43 := proposition_4_3 2048 8 r (by norm_num) (by norm_num) hr π h62
  have hZ0h := hZ0s.1.isHermitian
  have hσ'spec : Multiset.map (spec σ') Finset.univ.val = Multiset.map vv Finset.univ.val := by
    rw [spec_multiset_reindex E hZ0h]; exact h43.1
  have hsum_state : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {A : Matrix Y Y ℂ},
      IsState A → ∑ y, spec A y = 1 := by
    intro Y _ _ A hA
    have hAh := hA.1.isHermitian
    rw [spec_eq hAh]
    have h := hAh.trace_eq_sum_eigenvalues
    rw [hA.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    rw [h']
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp
  have hvv_sum : ∑ j, vv j = 1 := by
    rw [← sum_eq_of_multiset (fun t => t) h43.1]; exact hsum_state hZ0s
  have hwv_sum : ∑ j, wv j = 1 := by rw [hmajwv.2]; exact hvv_sum
  have hx_sum : ∑ i, x i = 1 := by
    rw [hx]
    rw [show ∑ i, ((wv ∘ e1) ∘ e2) i = ∑ i, (wv ∘ e1) i from Equiv.sum_comp e2 (wv ∘ e1)]
    rw [show ∑ i, (wv ∘ e1) i = ∑ j, wv j from Equiv.sum_comp e1 wv]
    exact hwv_sum
  have hK2 : (2 : ℝ) ≤ (Kof 2048 8 : ℝ) := by rw [hKofR]; norm_num
  have hwv_nn : ∀ j, 0 ≤ wv j := fun j => Finset.prod_nonneg (fun b _ => wProf_nonneg _)
  have hx_nn : ∀ i, 0 ≤ x i := fun i => hwv_nn _
  have hwv_le : ∀ j, wv j ≤ (1 / (32768 : ℝ)) ^ r := by
    intro j
    calc wv j = ∏ b, wProf 2048 8 (j b) := rfl
      _ ≤ ∏ _b : Fin r, (1 / (Kof 2048 8 : ℝ)) :=
          Finset.prod_le_prod (fun b _ => wProf_nonneg _) (fun b _ => wProf_le hK2 _)
      _ = (1 / (32768 : ℝ)) ^ r := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hKofR]
  have hKK : 0 < Kof 2048 8 * Kof 2048 8 := by rw [hKof]; norm_num
  set j1 : Fin r → Fin (Kof 2048 8 * Kof 2048 8) := fun _ => ⟨0, hKK⟩ with hj1
  set j0 : Fin r → Fin (Kof 2048 8 * Kof 2048 8) :=
    fun _ => ⟨Kof 2048 8 * Kof 2048 8 - 1, by omega⟩ with hj0
  have hwv1 : wv j1 = (1 / (32768 : ℝ)) ^ r := by
    rw [hwv, vecPow]
    simp only [hj1, wProf_zero hKK, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hKofR]
  have hwv0 : wv j0 = 0 := by
    rw [hwv, vecPow]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩)
      (wProf_last (by rw [hKof]; norm_num) hKK)
  set i1 := e2.symm (e1.symm j1) with hi1
  set i0 := e2.symm (e1.symm j0) with hi0
  have hxi1 : x i1 = (1 / (32768 : ℝ)) ^ r := by
    simp only [hx, hi1, Function.comp_apply, Equiv.apply_symm_apply]; exact hwv1
  have hxi0 : x i0 = 0 := by
    simp only [hx, hi0, Function.comp_apply, Equiv.apply_symm_apply]; exact hwv0
  have hxlast : x ⟨b - 1, by omega⟩ = 0 := by
    have h1 : x ⟨b - 1, by omega⟩ ≤ x i0 := he2 (show i0 ≤ ⟨b - 1, by omega⟩ by
      rw [Fin.le_def]; simp only; omega)
    linarith [hx_nn ⟨b - 1, by omega⟩]
  have hxfirst : 2 / (b : ℝ) ≤ x ⟨0, hb0'⟩ := by
    have h1 : x i1 ≤ x ⟨0, hb0'⟩ := he2 (show (⟨0, hb0'⟩ : Fin b) ≤ i1 by
      rw [Fin.le_def]; simp)
    rw [hxi1] at h1
    refine le_trans ?_ h1
    rw [hbr, div_pow, one_pow]
    have hp : (2 : ℝ) ≤ 32768 ^ r := by
      calc (2 : ℝ) ≤ 32768 := by norm_num
        _ = 32768 ^ 1 := (pow_one _).symm
        _ ≤ 32768 ^ r := pow_le_pow_right₀ (by norm_num) hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hxsup : (⨆ i, x i) = (1 / (32768 : ℝ)) ^ r := by
    apply le_antisymm
    · exact ciSup_le (fun i => hwv_le _)
    · rw [← hxi1]; exact le_ciSup (Set.finite_range _).bddAbove i1
  have hmajx : Majorized x (spec σ') := by
    obtain ⟨e3, he3⟩ := exists_equiv_of_map_eq (spec σ') vv e1 hσ'spec
    refine ⟨fun j hj => ?_, by rw [hx_sum, hsum_state hσ's]⟩
    rw [hx, topSum_perm, topSum_equiv, he3, topSum_equiv]
    exact hmajwv.1 j (by rw [← hcardY]; exact hj)
  have h46 := lemma_4_6 b hb0' ρ' σ' hρ's hσ's x he2 hx_nn hx_sum hxlast hxfirst hmajx δ htn hδb
  have hz0 : 0 ≤ (b : ℝ) * δ := by positivity
  have hz1 : (b : ℝ) * δ ≤ 1 / 2 := by
    have : ((2 : ℝ) ^ 16)⁻¹ ≤ 1 / 2 := by norm_num
    linarith
  have hlogz := log_one_sub_ge ((b : ℝ) * δ) hz0 hz1
  have hzz : (b : ℝ) * δ ≤ 1 / 65536 := by
    have : ((2 : ℝ) ^ 16)⁻¹ = 1 / 65536 := by norm_num
    linarith
  cases p with
  | top =>
    have h3 := h46.2.2.1
    rw [← hrenyi_re] at h3
    have hxtop : renyiVec ⊤ x = r * (15 * Real.log 2) := by
      show -Real.log (⨆ i, x i) = _
      rw [hxsup, Real.log_pow, one_div, Real.log_inv, hlogK]
      ring
    rw [hxtop] at h3
    rw [hgapZ]
    rw [hlogD, hb0] at hHC
    have hc : (1 : ℝ) / 2 + 1 / 1024 ≤ 15 * Real.log 2 - 2 * Real.log 34 := by linarith
    have hfin : (r : ℝ) * ((1 : ℝ) / 2 + 1 / 1024) ≤ r * (15 * Real.log 2 - 2 * Real.log 34) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  | coe q =>
    have hq : p0 ≤ q := WithTop.coe_le_coe.mp hp
    rcases le_or_gt q 2 with hq2 | hq2
    · -- `p₀ ≤ q ≤ 2`: support-tail bound
      set θ := min p0 (1 / 2) with hθdef
      have hθ0 : 0 < θ := lt_min hp0 (by norm_num)
      have hθ1 : θ ≤ 1 / 2 := min_le_right _ _
      have hθq : θ ≤ q := (min_le_left _ _).trans hq
      have hmono : renyi (q : WithTop ℝ) (Zout (brOf π) F) ≤ renyi (θ : WithTop ℝ) (Zout (brOf π) F) :=
        renyiVec_mono _ hspecZF_nn hspecZF_sum θ q hθ0 (by linarith) hθq
      set M : ℕ := 603979776 ^ r with hMdef
      have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
      have hMb : M < b := by
        rw [hMdef, hbdef, hDv, ← mul_pow]
        exact Nat.pow_lt_pow_left (by norm_num) (by omega)
      have hrank : σ'.rank ≤ M := by
        rw [hσ', Matrix.rank_reindex, (proposition_4_3 2048 8 r (by norm_num) (by norm_num) hr π h62).2,
          hMdef]
        exact Nat.pow_le_pow_left (by norm_num [MProf]) r
      have h45 := lemma_4_5 b M ρ' σ' hρ's hσ's hM1 hMb hrank δ htn θ hθ0 hθ1
      have hlogM : Real.log (M : ℝ) = r * (2 * Real.log 3 + 26 * Real.log 2) := by
        rw [hMdef]; push_cast
        rw [Real.log_pow, show (603979776 : ℝ) = 3 ^ 2 * 2 ^ 26 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        push_cast; ring
      have htail : 2 * ((b : ℝ) / M) * δ ^ θ ≤ ((2 : ℝ) ^ 15)⁻¹ := by
        have hδθ : δ ^ θ ≤ ((2 : ℝ) ^ (r + 16))⁻¹ := h78c
        have hbM : (b : ℝ) / M = ((16 : ℝ) / 9) ^ r := by
          rw [hbr, hMdef]; push_cast
          rw [← mul_pow, ← div_pow]; norm_num
        rw [hbM]
        have hpos : (0 : ℝ) ≤ ((16 : ℝ) / 9) ^ r := by positivity
        calc 2 * ((16 : ℝ) / 9) ^ r * δ ^ θ ≤ 2 * ((16 : ℝ) / 9) ^ r * ((2 : ℝ) ^ (r + 16))⁻¹ :=
              mul_le_mul_of_nonneg_left hδθ (by positivity)
          _ = ((8 : ℝ) / 9) ^ r * ((2 : ℝ) ^ 15)⁻¹ := by
              rw [pow_add, show ((16 : ℝ) / 9) = 2 * (8 / 9) by norm_num, mul_pow]
              field_simp
          _ ≤ 1 * ((2 : ℝ) ^ 15)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ 15)⁻¹ := one_mul _
      have hHmin := hHA q (by linarith) hq2
      rw [hlogD, ha0] at hHmin
      rw [hgapZ]
      have hR : renyi (q : WithTop ℝ) (Zout (brOf π) F) ≤
          r * (2 * Real.log 3 + 26 * Real.log 2) + ((2 : ℝ) ^ 15)⁻¹ := by
        calc renyi (q : WithTop ℝ) (Zout (brOf π) F) ≤ renyi (θ : WithTop ℝ) (Zout (brOf π) F) :=
              hmono
          _ = renyi (θ : WithTop ℝ) ρ' := hrenyi_re _
          _ ≤ Real.log M + 2 * ((b : ℝ) / M) * δ ^ θ := h45
          _ ≤ _ := by rw [hlogM]; linarith [htail]
      have hc0 : (1 : ℝ) / 2 + 1 / 1024 ≤
          4 * Real.log 2 - 2 * Real.log 3 - 2 * Real.log ((32768 + 1000 : ℝ) / 32768) := by
        linarith
      have hfin : (r : ℝ) * ((1 : ℝ) / 2 + 1 / 1024) ≤ r *
          (4 * Real.log 2 - 2 * Real.log 3 - 2 * Real.log ((32768 + 1000 : ℝ) / 32768)) :=
        mul_le_mul_of_nonneg_left hc0 (by positivity)
      have h2 : ((2 : ℝ) ^ 15)⁻¹ ≤ 1 / 16384 := by norm_num
      linarith
    · -- `q > 2`: smoothed majorization against `w^{⊗r}`
      set u := q - 2 with hu
      have hu0 : 0 < u := by linarith
      have hq' : q = 2 + u := by rw [hu]; ring
      have h2 := h46.2.1 q (by linarith)
      rw [← hrenyi_re] at h2
      -- `H_q(x) = r H_q(w)`
      have hxw : renyiVec (q : WithTop ℝ) x = renyiVec (q : WithTop ℝ) wv := by
        have hne1 : Nonempty (Fin b) := ⟨⟨0, hb0'⟩⟩
        have hne2 : Nonempty (Fin r → Fin (Kof 2048 8 * Kof 2048 8)) := ⟨j1⟩
        apply renyiVec_eq_of_multiset
        rw [hx, ← Multiset.map_map, Multiset.map_univ_val_equiv, ← Multiset.map_map,
          Multiset.map_univ_val_equiv]
      have hwpos : 0 < ∑ i, wProf 2048 8 i ^ q := by
        have h0 : wProf 2048 8 ⟨0, hKK⟩ = 1 / (Kof 2048 8 : ℝ) := wProf_zero hKK
        have hp0' : 0 < wProf 2048 8 ⟨0, hKK⟩ ^ q := by
          rw [h0]; exact Real.rpow_pos_of_pos (by positivity) q
        exact lt_of_lt_of_le hp0'
          (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (wProf_nonneg i) q) (Finset.mem_univ _))
      have hadd := renyiVec_vecPow (wProf 2048 8) wProf_nonneg r q (by linarith) hwpos
      have hHw := hd68.2.2 u hu0.le
      rw [← hq', hKofR] at hHw
      rw [hxw, hadd, hHw] at h2
      -- one-copy side
      have hHmin := hHB q hq2
      rw [hlogD, ha0, hb0] at hHmin
      rw [hgapZ]
      -- the smoothing loss
      have hloss : -(q / (q - 1) * Real.log (1 - (b : ℝ) * δ)) ≤ 4 * ((b : ℝ) * δ) := by
        have hq1 : 0 < q - 1 := by linarith
        have hfrac : q / (q - 1) ≤ 2 := by rw [div_le_iff₀ hq1]; linarith
        have hfrac0 : 0 ≤ q / (q - 1) := div_nonneg (by linarith) hq1.le
        have hl : 0 ≤ -Real.log (1 - (b : ℝ) * δ) := by
          have : Real.log (1 - (b : ℝ) * δ) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith)
          linarith
        calc -(q / (q - 1) * Real.log (1 - (b : ℝ) * δ))
            = q / (q - 1) * (-Real.log (1 - (b : ℝ) * δ)) := by ring
          _ ≤ 2 * (-Real.log (1 - (b : ℝ) * δ)) := mul_le_mul_of_nonneg_right hfrac hl
          _ ≤ 4 * ((b : ℝ) * δ) := by linarith
      -- AM-GM for the logarithm
      set L := Real.log ((32768 : ℝ) ^ u + 1 - 1 / 32768) with hL
      have hamgm : 3 / 4 * (Real.log (4 / 3) + u * (15 * Real.log 2)) +
          1 / 4 * (2 * Real.log 2 + Real.log (1 - 1 / 32768)) ≤ L := by
        have hKu : 0 < (32768 : ℝ) ^ u := by positivity
        have hconc := strictConcaveOn_log_Ioi.concaveOn.2
          (Set.mem_Ioi.mpr (show (0 : ℝ) < 4 / 3 * (32768 : ℝ) ^ u by positivity))
          (Set.mem_Ioi.mpr (show (0 : ℝ) < 4 * (1 - 1 / 32768) by norm_num))
          (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at hconc
        rw [show 3 / 4 * (4 / 3 * (32768 : ℝ) ^ u) + 1 / 4 * (4 * (1 - 1 / 32768)) =
          (32768 : ℝ) ^ u + 1 - 1 / 32768 by ring] at hconc
        rw [Real.log_mul (by norm_num) hKu.ne', Real.log_rpow (by norm_num), hlogK,
          Real.log_mul (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hconc
        push_cast at hconc
        rw [hL]; linarith
      have hlog43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_pow]; push_cast; ring
      have hlogK1 : -2 * (1 / 32768) ≤ Real.log (1 - 1 / 32768) :=
        log_one_sub_ge (1 / 32768) (by norm_num) (by norm_num)
      -- the constants `c₁, c₂`
      have hc1 : (1 : ℝ) / 2 + 1 / 1024 ≤ 3 / 4 * Real.log (4 / 3) + 1 / 2 * Real.log 2 +
          1 / 4 * Real.log (1 - 1 / 32768) - 2 * Real.log ((32768 + 1000 : ℝ) / 32768) := by
        rw [hlog43]; linarith
      have hc2 : (1 : ℝ) / 2 + 1 / 1024 ≤ 3 / 4 * (15 * Real.log 2) - 2 * Real.log 34 := by
        linarith
      have hkey : ((1 : ℝ) / 2 + 1 / 1024) * (1 + u) ≤
          L - 2 * Real.log ((32768 + 1000 : ℝ) / 32768) - 2 * u * Real.log 34 := by
        nlinarith [hamgm, hc1, hc2, mul_le_mul_of_nonneg_left hc2 hu0.le]
      have hu1 : 0 < 1 + u := by linarith
      have hA : (1 : ℝ) / 2 + 1 / 1024 ≤
          (L - 2 * Real.log ((32768 + 1000 : ℝ) / 32768) - 2 * u * Real.log 34) / (1 + u) := by
        rw [le_div_iff₀ hu1]; exact hkey
      have hrA := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ r by positivity)
      have hq2u : q - 2 = u := by rw [hu]
      have hq1u : q - 1 = 1 + u := by rw [hu]; ring
      rw [hq2u, hq1u] at hHmin
      have hid : 2 * (r * (15 * Real.log 2) -
          (r * Real.log ((32768 + 1000 : ℝ) / 32768) + u * (r * Real.log 34)) / (1 + u)) -
          (r * (2 * Real.log 32768 - L / (1 + u))) =
          r * ((L - 2 * Real.log ((32768 + 1000 : ℝ) / 32768) - 2 * u * Real.log 34) / (1 + u)) := by
        rw [hlogK]
        field_simp
        ring
      have hzz4 : 4 * ((b : ℝ) * δ) ≤ 1 / 16384 := by linarith
      linarith
