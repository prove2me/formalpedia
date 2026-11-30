-- Prove2me | solution 1 for MoserTardos.Pseudorandom.pProb_cylinder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:14:59.787665+00:00
-- url     : https://prove2.me/submissions/12fe8a1c-0199-483a-a5a9-194f0b86fb95

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Theorems.hex_7d.hex_5f.Thm_MoserTardos_Pseudorandom_pE_prod
public import Theorems.hex_c0.hex_be.Thm_MoserTardos_Pseudorandom_pProb_eq_pE

set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}
namespace Pseudorandom
theorem _root_.solution (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ∀ i ∈ S, ω i = x i) = ∏ i ∈ S, P i (x i) := by
  classical
  rw [pProb_eq_pE _ (fun ω => ∏ i, (if i ∈ S then (if ω i = x i then (1 : ℝ) else 0) else 1))]
  · rw [pE_prod (fun i a => if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1)]
    have : ∀ i, ∑ a, P i a * (if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1) =
        if i ∈ S then P i (x i) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hP.2 i]
    simp_rw [this]
    rw [prod_ite_mem univ S, univ_inter]
  · intro ω h
    refine prod_eq_one fun i _ => ?_
    split_ifs with h1 h2 <;> simp_all
  · intro ω h
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi, hne])
end Pseudorandom
