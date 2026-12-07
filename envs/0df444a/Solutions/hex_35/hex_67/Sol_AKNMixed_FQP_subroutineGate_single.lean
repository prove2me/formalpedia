-- Prove2me | solution 1 for AKNMixed.FQP.subroutineGate_single
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:00:25.899928+00:00
-- url     : https://prove2.me/submissions/8dede9d6-12ab-47dc-9f85-d5e072b00ea9

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_9d.hex_3f.Def_AKNMixed_FQP_ProbFun
import Definitions.hex_53.hex_7d.Def_AKNMixed_FQP_subroutineGate

open QAlgorithms AKNMixed.FQP Matrix

namespace SubroutineGateSingleAux

theorem key {m p : ℕ} (f : ProbFun m p) (i₁ i₂ : Qubits m) (j₁ j₂ : Qubits p) :
    ∑ d : Qubits m → Qubits p, (∏ i, f.prob i (d i)) *
        ((if d i₁ = j₁ then 1 else 0) * (if d i₂ = j₂ then 1 else 0)) =
      if i₁ = i₂ then (if j₁ = j₂ then f.prob i₁ j₁ else 0)
      else f.prob i₁ j₁ * f.prob i₂ j₂ := by
  have hrw : ∀ d : Qubits m → Qubits p, (∏ i, f.prob i (d i)) *
        ((if d i₁ = j₁ then (1:ℝ) else 0) * (if d i₂ = j₂ then 1 else 0)) =
      ∏ i, (f.prob i (d i) * ((if i = i₁ then (if d i = j₁ then 1 else 0) else 1) *
        (if i = i₂ then (if d i = j₂ then 1 else 0) else 1))) := by
    intro d
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  simp_rw [hrw]
  rw [← Fintype.prod_sum (fun i j => f.prob i j * ((if i = i₁ then (if j = j₁ then 1 else 0) else 1) *
        (if i = i₂ then (if j = j₂ then 1 else 0) else 1)))]
  by_cases h : i₁ = i₂
  · subst h
    rw [if_pos rfl]
    have hc : ∀ i, (∑ j, f.prob i j * ((if i = i₁ then (if j = j₁ then (1:ℝ) else 0) else 1) *
        (if i = i₁ then (if j = j₂ then 1 else 0) else 1))) =
        if i = i₁ then (if j₁ = j₂ then f.prob i₁ j₁ else 0) else 1 := by
      intro i
      by_cases hi : i = i₁
      · subst hi
        by_cases hj : j₁ = j₂
        · subst hj; simp
        · simp [hj, ← ite_and]
          exact Finset.sum_eq_zero fun j _ => if_neg fun h => hj (h.2.symm.trans h.1)
      · simp [hi, f.sum_one]
    simp_rw [hc]
    simp [Finset.prod_ite_eq']
  · rw [if_neg h]
    have hc : ∀ i, (∑ j, f.prob i j * ((if i = i₁ then (if j = j₁ then (1:ℝ) else 0) else 1) *
        (if i = i₂ then (if j = j₂ then 1 else 0) else 1))) =
        (if i = i₁ then f.prob i₁ j₁ else 1) * (if i = i₂ then f.prob i₂ j₂ else 1) := by
      intro i
      by_cases hi : i = i₁
      · subst hi; simp [h]
      · by_cases hi2 : i = i₂
        · subst hi2; simp [hi]
        · simp [hi, hi2, f.sum_one]
    simp_rw [hc]
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']

theorem conj_single {m p : ℕ} (d : Qubits m → Qubits p) (i₁ i₂ : Qubits m) :
    detPerm d * Matrix.single (i₁, (fun _ => false : Qubits p))
        (i₂, (fun _ => false : Qubits p)) (1 : ℂ) * (detPerm d)ᴴ =
      Matrix.single (i₁, d i₁) (i₂, d i₂) 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp [Matrix.mul_apply, Matrix.single_apply, detPerm, Matrix.conjTranspose_apply]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (i₂, fun _ => false) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [Bool.false_xor]
  by_cases h1 : i₁ = a₁ <;> by_cases h2 : d i₁ = a₂ <;> by_cases h3 : i₂ = b₁ <;>
    by_cases h4 : d i₂ = b₂ <;> simp_all [eq_comm]

end SubroutineGateSingleAux

open SubroutineGateSingleAux in
theorem solution {m p : ℕ} (f : ProbFun m p) (i₁ i₂ : Qubits m) :
    subroutineGate f (Matrix.single (i₁, (fun _ => false : Qubits p))
        (i₂, (fun _ => false : Qubits p)) 1) =
      if i₁ = i₂ then
        ∑ j : Qubits p, ((f.prob i₁ j : ℝ) : ℂ) • Matrix.single (i₁, j) (i₁, j) 1
      else
        ∑ j₁ : Qubits p, ∑ j₂ : Qubits p,
          ((f.prob i₁ j₁ * f.prob i₂ j₂ : ℝ) : ℂ) • Matrix.single (i₁, j₁) (i₂, j₂) 1 := by
  simp only [subroutineGate, conj_single]
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  have hL : (∑ x : Qubits m → Qubits p, ((∏ i, f.prob i (x i) : ℝ) : ℂ) •
      single (i₁, x i₁) (i₂, x i₂) (1 : ℂ)) (a₁, a₂) (b₁, b₂) =
      if i₁ = a₁ ∧ i₂ = b₁ then
        ((∑ d : Qubits m → Qubits p, (∏ i, f.prob i (d i)) *
          ((if d i₁ = a₂ then 1 else 0) * (if d i₂ = b₂ then 1 else 0)) : ℝ) : ℂ)
      else 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, Prod.mk.injEq]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      push_cast
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h2 : d i₁ = a₂ <;> by_cases h4 : d i₂ = b₂ <;> simp [h2, h4]
    · refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (by tauto)]; simp
  rw [hL]
  by_cases h : i₁ = a₁ ∧ i₂ = b₁
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, key]
    split_ifs with hh hj
    · subst hh hj
      simp [Matrix.sum_apply, single_apply]
    · subst hh
      simp [Matrix.sum_apply, single_apply]
      exact (Finset.sum_eq_zero fun c _ => if_neg fun h => hj (h.1.symm.trans h.2)).symm
    · simp [Matrix.sum_apply, single_apply, ite_and, Finset.sum_ite_eq']
  · rw [if_neg h]
    split_ifs with hh
    · subst hh
      simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, Prod.mk.injEq]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [if_neg (by tauto)]; simp
    · simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, Prod.mk.injEq]
      refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_).symm
      rw [if_neg (by tauto)]; simp
