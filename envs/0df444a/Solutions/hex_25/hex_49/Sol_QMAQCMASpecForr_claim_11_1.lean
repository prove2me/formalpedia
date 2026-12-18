-- Prove2me | solution 1 for QMAQCMASpecForr.claim_11_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:20:06.38634+00:00
-- url     : https://prove2.me/submissions/80051262-dc97-4cf1-9459-8a9de7383f07

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Claim111Proof

variable {n : ℕ}

lemma neg_one_pow_card {α : Type} (s : Finset α) :
    ((-1 : ℂ) ^ s.card) = if Odd s.card then -1 else 1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · rw [Nat.not_odd_iff_even] at h
    exact h.neg_one_pow

/-- Product form of the sign `(−1)^{x·y}`. -/
lemma sgnC_eq_prod (x y : Cube n) : sgnC x y = ∏ b, (if x b && y b then (-1 : ℂ) else 1) := by
  unfold sgnC dotC
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [neg_one_pow_card]
  simp only [decide_eq_true_eq]

/-- Orthogonality of characters: `∑_x (−1)^{x·y} = 2^n [y = 0]`. -/
lemma sum_sgnC (y : Cube n) : ∑ x : Cube n, sgnC x y = if y = zeroC n then (2 : ℂ) ^ n else 0 := by
  simp_rw [sgnC_eq_prod]
  have h := Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bool)
    (fun b c => if c && y b then (-1 : ℂ) else 1)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have hb : ∀ b : Fin n, (∑ c : Bool, (if c && y b then (-1 : ℂ) else 1)) =
      if y b then 0 else 2 := by
    intro b
    cases hy : y b <;> simp [hy] <;> norm_num
  simp_rw [hb]
  split_ifs with hy
  · subst hy
    simp [zeroC]
  · have : ∃ b, y b = true := by
      by_contra hc
      push Not at hc
      apply hy
      funext b
      simpa [zeroC] using hc b
    obtain ⟨b, hb⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [hb]

/-- `∑_x â†_x = 2^{n/2} ã†_0`. -/
lemma sum_adagP (k k' : ℕ) :
    ∑ x : Cube n, adagP (k := k) (k' := k') x =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ) • adagM (k := k) (k' := k') (zeroC n) := by
  unfold adagP
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_sgnC]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [smul_smul]
  congr 1
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hs : Real.sqrt (2 ^ n) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hsq : (Real.sqrt (2 ^ n)) * Real.sqrt (2 ^ n) = 2 ^ n := Real.mul_self_sqrt h2.le
  have hsqC : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) = (2 : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, hsq]
    push_cast
    ring
  have hsC : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp
  rw [← hsqC]
  push_cast
  ring

/-- `∑_s â†_{s₁} ⋯ â†_{s_ℓ} |vac⟩ = 2^{nℓ/2} (ã†_0)^ℓ |vac⟩`. -/
lemma sum_createPos (ℓ : ℕ) :
    ∑ s : Fin ℓ → Cube n, createPos ℓ s =
      (((Real.sqrt (2 ^ n) : ℝ) : ℂ) ^ ℓ) • createMom ℓ (fun _ => zeroC n) := by
  induction ℓ with
  | zero =>
    simp only [pow_zero, one_smul]
    rw [Fintype.sum_unique]
    rfl
  | succ ℓ ih =>
    have hsplit : ∑ s : Fin (ℓ + 1) → Cube n, createPos (ℓ + 1) s =
        ∑ x : Cube n, ∑ t : Fin ℓ → Cube n,
          adagP (k := ℓ) (k' := ℓ + 1) x *ᵥ createPos ℓ t := by
      rw [← Fintype.sum_prod_type']
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Cube n)).sum_comp]
      apply Finset.sum_congr rfl
      intro p _
      show adagP (k := ℓ) (k' := ℓ + 1) ((Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) 0) *ᵥ
          createPos ℓ (fun i => (Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) i.succ) = _
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsplit]
    simp_rw [← Matrix.mulVec_sum]
    rw [ih]
    simp_rw [Matrix.mulVec_smul]
    rw [← Finset.smul_sum, ← Matrix.sum_mulVec, sum_adagP, Matrix.smul_mulVec, smul_smul]
    show _ = (((Real.sqrt (2 ^ n) : ℝ) : ℂ) ^ (ℓ + 1)) •
      (adagM (k := ℓ) (k' := ℓ + 1) (zeroC n) *ᵥ createMom ℓ (fun _ => zeroC n))
    rw [pow_succ]

end Claim111Proof

open Claim111Proof

/-- **Claim 11.1** (arXiv:2511.09551v2, p. 51). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    initS n ℓ = ∑ s : Fin ℓ → Cube n, (msumWeight s : ℂ) •
      ((Real.sqrt ((ℓ.factorial : ℝ) /
          ((2 : ℝ) ^ (n * ℓ) * ∏ x, ((cnt s x).factorial : ℝ))) : ℂ) • ttVec s) := by
  have hcoef : ∀ s : Fin ℓ → Cube n, (msumWeight s : ℂ) •
      ((Real.sqrt ((ℓ.factorial : ℝ) /
          ((2 : ℝ) ^ (n * ℓ) * ∏ x, ((cnt s x).factorial : ℝ))) : ℂ) • ttVec s) =
      ((((Real.sqrt (ℓ.factorial : ℝ))⁻¹ * ((Real.sqrt (2 ^ n)) ^ ℓ)⁻¹ : ℝ) : ℂ)) •
        createPos ℓ s := by
    intro s
    unfold ttVec msumWeight
    rw [smul_smul, smul_smul]
    congr 1
    set Pr : ℝ := ∏ x, ((cnt s x).factorial : ℝ) with hPr
    have hP : 0 < Pr := Finset.prod_pos (fun x _ => by exact_mod_cast Nat.factorial_pos _)
    have hF : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos _
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have h2l : (2 : ℝ) ^ (n * ℓ) = (Real.sqrt (2 ^ n)) ^ ℓ * (Real.sqrt (2 ^ n)) ^ ℓ := by
      rw [← mul_pow, Real.mul_self_sqrt h2.le, ← pow_mul]
    rw [h2l]
    have hsP : Real.sqrt Pr * Real.sqrt Pr = Pr := Real.mul_self_sqrt hP.le
    have hsF : Real.sqrt (ℓ.factorial : ℝ) * Real.sqrt (ℓ.factorial : ℝ) = ℓ.factorial :=
      Real.mul_self_sqrt hF.le
    have hsPpos : 0 < Real.sqrt Pr := Real.sqrt_pos.mpr hP
    have hsFpos : 0 < Real.sqrt (ℓ.factorial : ℝ) := Real.sqrt_pos.mpr hF
    have hs2pos : 0 < (Real.sqrt (2 ^ n)) ^ ℓ := pow_pos (Real.sqrt_pos.mpr h2) ℓ
    have hsq : Real.sqrt ((ℓ.factorial : ℝ) /
        ((Real.sqrt (2 ^ n)) ^ ℓ * (Real.sqrt (2 ^ n)) ^ ℓ * Pr)) =
        Real.sqrt (ℓ.factorial : ℝ) / ((Real.sqrt (2 ^ n)) ^ ℓ * Real.sqrt Pr) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul_self hs2pos.le]
    rw [hsq]
    push_cast
    have hsPC : ((Real.sqrt Pr : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsPpos.ne'
    have hsFC : ((Real.sqrt (ℓ.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsFpos.ne'
    have hs2C : (((Real.sqrt (2 ^ n)) : ℝ) : ℂ) ^ ℓ ≠ 0 := by
      have : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr h2).ne'
      exact pow_ne_zero _ this
    have hFC : ((ℓ.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
    have hPC : ((Pr : ℝ) : ℂ) = ((Real.sqrt Pr : ℝ) : ℂ) * ((Real.sqrt Pr : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsP]
    have hFC' : ((ℓ.factorial : ℝ) : ℂ) =
        ((Real.sqrt (ℓ.factorial : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ℓ.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsF]
    have hFCn : ((ℓ.factorial : ℕ) : ℂ) =
        ((Real.sqrt (ℓ.factorial : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ℓ.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← hFC']
      push_cast
      rfl
    rw [hPC, hFCn]
    field_simp
  simp_rw [hcoef]
  rw [← Finset.smul_sum, sum_createPos, smul_smul]
  unfold initS
  congr 1
  push_cast
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hs2C : (((Real.sqrt (2 ^ n)) : ℝ) : ℂ) ^ ℓ ≠ 0 := by
    have : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr h2).ne'
    exact pow_ne_zero _ this
  field_simp
