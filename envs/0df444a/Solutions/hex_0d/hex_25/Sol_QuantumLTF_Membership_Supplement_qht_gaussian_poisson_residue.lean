-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_gaussian_poisson_residue
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:21:13.826582+00:00
-- url     : https://prove2.me/submissions/38fda062-e014-4adf-9317-ac6c633dc575

import Mathlib
import Theorems.hex_ea.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_lattice_tail

open QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem residue (f : ℤ → ℂ) (hf : Summable f) (n : ℕ) :
    (∑' j : ℤ, f j) =
      (∑ j ∈ Finset.range n, f j) +
      (∑ j ∈ Finset.range n, f (-((j:ℤ)+1))) +
      (∑' j : ℕ, f (j+n)) + (∑' j : ℕ, f (-((j:ℤ)+n+1))) := by
  have hp : Summable (fun j : ℕ => f j) := hf.comp_injective Nat.cast_injective
  have hm : Summable (fun j : ℕ => f (-((j:ℤ)+1))) := hf.comp_injective (fun a b H => by omega)
  rw [tsum_of_nat_of_neg_add_one hp hm,
    ← hp.sum_add_tsum_nat_add n,← hm.sum_add_tsum_nat_add n]
  push_cast
  ring

private theorem tail (u : ℕ → ℂ) {A R h c : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hh : 0 < h) (hc : 0 < c)
    (hu : ∀ j, ‖u j‖ ≤ A*Real.exp (-c*(R+(j:ℝ)*h)^2)) :
    ‖∑' j, u j‖ ≤ A*Real.exp (-c*R^2)/(1-Real.exp (-2*c*R*h)) := by
  obtain ⟨hi,hb⟩ := qht_gaussian_lattice_tail hA hR hh hc u hu
  exact (norm_tsum_le_tsum_norm hi.norm).trans hb

theorem solution
    (f F : ℤ → ℂ) (hf : Summable f) (hF : Summable F)
    {h H A B c d s : ℝ} (hh : 0 < h) (hH : 0 < H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 < d)
    (hs : |s| ≤ H/2) (n : ℕ) (hn : 0 < n)
    (hfG : ∀ j : ℤ, ‖f j‖ ≤ A*Real.exp (-c*(h*(j:ℝ))^2))
    (hFG : ∀ j : ℤ, ‖F j‖ ≤ B*Real.exp (-d*(s+H*(j:ℝ))^2))
    (hP : (h:ℂ)*(∑' j : ℤ, f j) = ∑' j : ℤ, F j) :
    ‖(h:ℂ)*((∑ j ∈ Finset.range n, f j)+(∑ j ∈ Finset.range n, f (-((j:ℤ)+1))))-F 0‖ ≤
      2*h*(A*Real.exp (-c*(h*n)^2)/(1-Real.exp (-2*c*(h*n)*h))) +
      2*(B*Real.exp (-d*(H/2)^2)/(1-Real.exp (-2*d*(H/2)*H))) := by
  let S := (∑ j ∈ Finset.range n, f j)+(∑ j ∈ Finset.range n, f (-((j:ℤ)+1)))
  let R : ℝ := h*n
  let T : ℝ := H/2
  let U := A*Real.exp (-c*R^2)/(1-Real.exp (-2*c*R*h))
  let V := B*Real.exp (-d*T^2)/(1-Real.exp (-2*d*T*H))
  let P := ∑' j : ℕ, f (j+n)
  let N := ∑' j : ℕ, f (-((j:ℤ)+n+1))
  let P' := ∑' j : ℕ, F (j+1)
  let N' := ∑' j : ℕ, F (-((j:ℤ)+1))
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have envelope {a c x X : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
      (hx : 0 ≤ x) (hX : x ≤ |X|) :
      a*Real.exp (-c*X^2) ≤ a*Real.exp (-c*x^2) := by
    have H := mul_self_le_mul_self hx hX
    rw [← pow_two,← pow_two,sq_abs] at H
    have he := mul_le_mul_of_nonneg_left H hc
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha
  have hP₁ : ‖P‖ ≤ U := by
    refine tail (fun j : ℕ => f (j+n)) hA hR hh hc fun j => (hfG _).trans ?_
    apply envelope hA hc.le (by positivity)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    unfold R
    ring_nf
    rfl
  have hN₁ : ‖N‖ ≤ U := by
    refine tail (fun j : ℕ => f (-((j:ℤ)+n+1))) hA hR hh hc fun j => (hfG _).trans ?_
    apply envelope hA hc.le (by positivity)
    push_cast
    have H : h * -((j:ℝ)+(n:ℝ)+1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh.le (neg_nonpos.mpr (by positivity))
    rw [abs_of_nonpos H]
    unfold R
    nlinarith
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  have hP₂ : ‖P'‖ ≤ V := by
    refine tail (fun j : ℕ => F (j+1)) hB hT hH hd fun j => (hFG _).trans ?_
    apply envelope hB hd.le (by positivity)
    push_cast
    apply (le_abs_self _).trans' ?_
    unfold T
    nlinarith
  have hN₂ : ‖N'‖ ≤ V := by
    refine tail (fun j : ℕ => F (-((j:ℤ)+1))) hB hT hH hd fun j => (hFG _).trans ?_
    apply envelope hB hd.le (by positivity)
    push_cast
    apply (neg_le_abs _).trans' ?_
    unfold T
    nlinarith
  have hf' : (∑' j : ℤ, f j) = S+P+N := residue f hf n
  have hF' : (∑' j : ℤ, F j) = F 0+P'+N' := by
    have hp : Summable (fun j : ℕ => F j) := hF.comp_injective Nat.cast_injective
    have hm : Summable (fun j : ℕ => F (-((j:ℤ)+1))) := hF.comp_injective (fun a b H => by omega)
    rw [tsum_of_nat_of_neg_add_one hp hm,← hp.sum_add_tsum_nat_add 1]
    simp [P',N',add_assoc]
  have he : (h:ℂ)*S-F 0 = (P'+N') - (h:ℂ)*(P+N) := by
    rw [hf',hF'] at hP
    linear_combination hP
  change ‖(h:ℂ)*S-F 0‖ ≤ 2*h*U + 2*V
  rw [he]
  have hfirst : ‖P'+N'‖ ≤ 2*V :=
    (norm_add_le _ _).trans ((add_le_add hP₂ hN₂).trans_eq (by ring))
  have hlast : ‖(h:ℂ)*(P+N)‖ ≤ 2*h*U := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    have hbnd := (norm_add_le P N).trans (add_le_add hP₁ hN₁)
    exact (mul_le_mul_of_nonneg_left hbnd hh.le).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hlast).trans_eq (by ring))
