-- Prove2me | solution 1 for BoundEntPPT.partialTranspose_posSemidef_iff_copies
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:40:38.662356+00:00
-- url     : https://prove2.me/submissions/703de352-c207-4313-91a9-c42ebd1826f1

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f7.hex_17.Def_QAlgorithms_Papers_Independent_Information100_P04
open scoped Matrix ComplexOrder
open QAlgorithms.Papers.Independent.Information100.P04

theorem w14_ptc_fwd {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : Matrix (A × B) (A × B) ℂ) (hH : H.PosSemidef) (N : ℕ) :
    (copies H N).PosSemidef := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hH
  have key : copies H N = ∑ f : Fin N → Fin m,
      Matrix.vecMulVec (fun p : (Fin N → A) × (Fin N → B) => ∏ k, v (f k) (p.1 k, p.2 k))
        (star (fun p : (Fin N → A) × (Fin N → B) => ∏ k, v (f k) (p.1 k, p.2 k))) := by
    ext p q
    simp only [copies, hv, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_prod]
    rw [Finset.prod_univ_sum]
    simp [Finset.prod_mul_distrib]
  rw [key]
  exact Matrix.posSemidef_sum _ fun f _ => Matrix.posSemidef_vecMulVec_self_star _

theorem w14_ptc_quad {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : Matrix (A × B) (A × B) ℂ) (N : ℕ) (y : Fin N → (A × B → ℂ)) :
    star (fun p : (Fin N → A) × (Fin N → B) => ∏ k, y k (p.1 k, p.2 k)) ⬝ᵥ
      (copies H N *ᵥ (fun p : (Fin N → A) × (Fin N → B) => ∏ k, y k (p.1 k, p.2 k))) =
    ∏ k, star (y k) ⬝ᵥ (H *ᵥ y k) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, copies, star_prod]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => A) (fun _ => B)).symm.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => A) (fun _ => B)).symm.sum_comp]
  rfl

theorem w14_ptc_bwd {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H : Matrix (A × B) (A × B) ℂ) (hH : H.IsHermitian) (htr : H.trace = 1) (n : ℕ)
    (hc : (copies H (n + 1)).PosSemidef) : H.PosSemidef := by
  -- a positive diagonal entry
  have hre : ∑ i, (H i i).re = 1 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace] using this
  obtain ⟨e, he⟩ : ∃ e, 0 < (H e e).re := by
    by_contra hne
    push Not at hne
    have : ∑ i, (H i i).re ≤ 0 := Finset.sum_nonpos fun i _ => hne i
    linarith
  have him : (H e e).im = 0 := by
    have := hH.apply e e
    exact Complex.conj_eq_iff_im.mp this
  have hee : star (Pi.single e (1 : ℂ)) ⬝ᵥ (H *ᵥ Pi.single e (1 : ℂ)) = ((H e e).re : ℂ) := by
    rw [← Pi.single_star]
    simp [Complex.ext_iff, him]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hc).2
    (fun p : (Fin (n + 1) → A) × (Fin (n + 1) → B) =>
      ∏ k, (Fin.cons v (fun _ => Pi.single e (1 : ℂ)) : Fin (n + 1) → (A × B → ℂ)) k (p.1 k, p.2 k))
  rw [w14_ptc_quad, Fin.prod_univ_succ] at h1
  simp only [Fin.cons_zero, Fin.cons_succ, hee, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h1
  set c := star v ⬝ᵥ (H *ᵥ v) with hcdef
  set r := (H e e).re with hr
  have hrn : 0 < r ^ n := pow_pos he n
  rw [← Complex.ofReal_pow] at h1
  rw [Complex.nonneg_iff] at h1 ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add] at h1
  constructor
  · exact nonneg_of_mul_nonneg_left h1.1 hrn
  · have := h1.2
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h.symm
    · exact absurd h hrn.ne'

theorem solution {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (N : ℕ) (hN : 1 ≤ N) :
    (QAlgorithms.Papers.Independent.Information100.P04.gamma ρ).PosSemidef ↔
      (QAlgorithms.Papers.Independent.Information100.P04.gamma
        (QAlgorithms.Papers.Independent.Information100.P04.copies ρ N)).PosSemidef := by
  have e : gamma (copies ρ N) = copies (gamma ρ) N := rfl
  rw [e]
  constructor
  · intro h
    exact w14_ptc_fwd _ h N
  · intro h
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hherm : (gamma ρ).IsHermitian := by
      ext i j
      have := hρ.1.1.apply (i.1, j.2) (j.1, i.2)
      simpa [gamma] using this
    have htr : (gamma ρ).trace = 1 := by
      rw [← hρ.2]
      rfl
    exact w14_ptc_bwd _ hherm htr n h
