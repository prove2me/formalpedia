-- Prove2me | solution 1 for OptimalSignalEnsembles.donald_identity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:00:33.326152+00:00
-- url     : https://prove2.me/submissions/69fa4205-f2ef-432c-a310-9028e914e787

import Mathlib
import Definitions.hex_c1.hex_8a.Def_pme_quantum_basics
import Definitions.hex_38.hex_4c.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.hex_65.hex_b9.Def_OptimalSignalEnsembles_holevoChi

set_option linter.unusedSectionVars false
open ProjectiveMeasurementEquilibration OptimalSignalEnsembles
open scoped ComplexOrder
open Matrix

namespace OSEAux

variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}

lemma avg_ker {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (v : d → ℂ)
    (hv : avgState p ρ *ᵥ v = 0) (k : Fin n) (hk : p k ≠ 0) : ρ k *ᵥ v = 0 := by
  have hpos : ∀ j, 0 ≤ (p j : ℂ) * (star v ⬝ᵥ (ρ j *ᵥ v)) := by
    intro j
    exact mul_nonneg (by exact_mod_cast hens.1 j) ((hens.2.2 j).1.dotProduct_mulVec_nonneg v)
  have hsum : ∑ j, (p j : ℂ) * (star v ⬝ᵥ (ρ j *ᵥ v)) = 0 := by
    have : star v ⬝ᵥ (avgState p ρ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [← this, avgState, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).1 hsum k (Finset.mem_univ _)
  have hpk : (p k : ℂ) ≠ 0 := by exact_mod_cast hk
  have : star v ⬝ᵥ (ρ k *ᵥ v) = 0 := (mul_eq_zero.1 h0).resolve_left hpk
  exact ((hens.2.2 k).1.dotProduct_mulVec_zero_iff v).1 this

lemma supp_avg {p : Fin n → ℝ} {ρ : Fin n → Matrix d d ℂ}
    (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) (k : Fin n) (hk : p k ≠ 0) :
    SupportLE (ρ k) (avgState p ρ) := fun v hv => avg_ker hens v hv k hk

/-- the real-valued relative entropy expression -/
noncomputable def relR (ρ σ : Matrix d d ℂ) : ℝ := (ρ * (matrixLog ρ - matrixLog σ)).trace.re

lemma term_eq (p : ℝ) (ρ σ : Matrix d d ℂ) (h : p ≠ 0 → SupportLE ρ σ) :
    (p : EReal) * relEntropy ρ σ = ((p * relR ρ σ : ℝ) : EReal) := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [relEntropy, if_pos (h hp), EReal.coe_mul]; rfl

lemma coe_sum (f : Fin n → ℝ) : ((∑ k, f k : ℝ) : EReal) = ∑ k, (f k : EReal) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

lemma sum_top {f : Fin n → EReal} (hf : ∀ k, f k ≠ ⊥) (k : Fin n) (hk : f k = ⊤) :
    ∑ j, f j = ⊤ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk]
  apply EReal.top_add_of_ne_bot
  induction (Finset.univ.erase k) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hf a, ih⟩

lemma relEntropy_ne_bot (ρ σ : Matrix d d ℂ) : relEntropy ρ σ ≠ ⊥ := by
  unfold relEntropy; split_ifs <;> simp

lemma term_ne_bot {p : ℝ} (hp : 0 ≤ p) (ρ σ : Matrix d d ℂ) :
    (p : EReal) * relEntropy ρ σ ≠ ⊥ := by
  rcases hp.lt_or_eq with hp | hp
  · unfold relEntropy; split_ifs
    · exact (EReal.coe_mul _ _ ▸ EReal.coe_ne_bot _)
    · rw [EReal.coe_mul_top_of_pos hp]; simp
  · simp [← hp]

lemma trace_lin (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (L : Matrix d d ℂ) :
    ∑ k, p k * (ρ k * L).trace.re = (avgState p ρ * L).trace.re := by
  rw [avgState, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma sum_relR (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (σ : Matrix d d ℂ) :
    ∑ k, p k * relR (ρ k) σ =
      holevoChi p ρ + ((avgState p ρ * (matrixLog (avgState p ρ) - matrixLog σ)).trace.re) := by
  have e1 : ∀ k, p k * relR (ρ k) σ = p k * (ρ k * matrixLog (ρ k)).trace.re
      - p k * (ρ k * matrixLog σ).trace.re := by
    intro k; simp only [relR, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  simp only [e1, Finset.sum_sub_distrib, trace_lin, holevoChi, vonNeumannEntropy,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

end OSEAux

open OSEAux

theorem solution {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ)
    (σ : Matrix d d ℂ) (hσ : IsDensityMatrix σ) :
    ∑ k, (p k : EReal) * relEntropy (ρ k) σ =
      (holevoChi p ρ : EReal) + relEntropy (avgState p ρ) σ := by
  by_cases hs : SupportLE (avgState p ρ) σ
  · have : ∀ k, (p k : EReal) * relEntropy (ρ k) σ = ((p k * relR (ρ k) σ : ℝ) : EReal) :=
      fun k => term_eq _ _ _ (fun hk v hv => avg_ker hens v (hs v hv) k hk)
    rw [Finset.sum_congr rfl (fun k _ => this k), ← coe_sum, sum_relR, relEntropy, if_pos hs,
      EReal.coe_add]
  · rw [relEntropy, if_neg hs, EReal.coe_add_top]
    obtain ⟨v, hv1, hv2⟩ : ∃ v, σ *ᵥ v = 0 ∧ avgState p ρ *ᵥ v ≠ 0 := by
      by_contra h; push Not at h; exact hs h
    obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 ∧ ρ k *ᵥ v ≠ 0 := by
      by_contra h; push Not at h
      apply hv2
      rw [avgState, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : p j = 0
      · simp [hj]
      · rw [Matrix.smul_mulVec, h j hj, smul_zero]
    refine sum_top (fun j => term_ne_bot (hens.1 j) _ _) k ?_
    have hpk : 0 < p k := lt_of_le_of_ne (hens.1 k) (Ne.symm hk.1)
    have hns : ¬ SupportLE (ρ k) σ := fun h => hk.2 (h v hv1)
    rw [relEntropy, if_neg hns, EReal.coe_mul_top_of_pos hpk]
