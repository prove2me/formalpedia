-- Prove2me | Definitions.hex_c6.hex_a5.Def_CVQC_CCZChronologicalWeights
-- name    : CVQC_CCZChronologicalWeights
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:03:32.507414+00:00
-- url     : https://prove2.me/theorems/c6a519cf-6d11-5a86-90bf-e95eca6ccf2f
-- title:
--   CCZ Chronological Weights
-- statement:
--   Bounds the weight of clear refinements at the first high CCZ node and decomposes the accepted chronological readout according to the first high node or success to the end.
--
--   The corresponding Lean sources are [Lem_QSampVerif_CCZNativeOriginalWeightedFirstHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalWeightedFirstHigh.lean), [Lem_QSampVerif_CCZNativeOriginalChronologicalWeights](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalChronologicalWeights.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalWeightedFirstHigh.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_dd.hex_d4.Def_CVQC_Authentication_a603d9090f
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalWeightedFirstHigh


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms Distillation
open scoped Classical

/-- Clear refinements of one original ciphertext history may have
code-dependent weights. Their conditional weights sum to at most one
before averaging the code, so the same unchecked-support estimate
applies to the complete history. -/
theorem originalCCZWeightedFirstHigh_le {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (N k : ℕ) (t unchecked : Finset V) (hCard : Fintype.card V = 3*N)
    (hSupport : k ≤ t.card) (hUnchecked : unchecked.card = 2*N)
    (budget : ℝ) (hBudget : 0 ≤ budget)
    (weight mass : Equiv.Perm V → I → ℝ) (hWeight : ∀ π i, 0 ≤ weight π i)
    (hSum : ∀ π, (∑ i, weight π i) ≤ 1)
    (hMass : ∀ π i, mass π i ≤
      if t.map π.symm.toEmbedding ⊆ unchecked then budget else 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ π, ∑ i, weight π i * mass π i) ≤
      (2/3 : ℝ)^k * budget := by
  let F (π : Equiv.Perm V) := ∑ i, weight π.symm i * mass π.symm i
  have hPoint (π : Equiv.Perm V) : F π ≤
      if t.map π.toEmbedding ⊆ unchecked then budget else 0 := by
    let d : ℝ := if t.map π.toEmbedding ⊆ unchecked then budget else 0
    have hd : 0 ≤ d := by
      dsimp only [d]
      split
      · exact hBudget
      · exact le_rfl
    calc
      F π ≤ ∑ i, weight π.symm i * d := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by simpa only [Equiv.symm_symm,d] using hMass π.symm i) (hWeight π.symm i)
      _ = (∑ i, weight π.symm i) * d := (Finset.sum_mul _ _ _).symm
      _ ≤ 1*d := mul_le_mul_of_nonneg_right (hSum π.symm) hd
      _ = _ := one_mul _
  have h := highWeightMeasurement_mass_le (V := V) N k hCard t unchecked hSupport hUnchecked budget hBudget F hPoint
  rw [show (∑ π, F π) = ∑ π : Equiv.Perm V, ∑ i, weight π i * mass π i from
    Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (fun π => ∑ i, weight π i * mass π i)] at h
  exact h.trans_eq (mul_comm _ _)

/-- The strict private refinement index may itself depend on the code.
The original visible branch still has the same reference budget and
the same unchecked-support event. -/
theorem originalCCZWeightedFirstHigh_dependent_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : Equiv.Perm V → Type*) [∀ π, Fintype (H π)]
    (N k : ℕ) (t unchecked : Finset V) (hCard : Fintype.card V = 3*N)
    (hSupport : k ≤ t.card) (hUnchecked : unchecked.card = 2*N)
    (budget : ℝ) (hBudget : 0 ≤ budget)
    (weight mass : (π : Equiv.Perm V) → H π → ℝ) (hWeight : ∀ π i, 0 ≤ weight π i)
    (hSum : ∀ π, (∑ i, weight π i) ≤ 1)
    (hMass : ∀ π i, mass π i ≤
      if t.map π.symm.toEmbedding ⊆ unchecked then budget else 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ π, ∑ i, weight π i * mass π i) ≤
      (2/3 : ℝ)^k * budget := by
  let F (π : Equiv.Perm V) := ∑ i, weight π.symm i * mass π.symm i
  have hPoint (π : Equiv.Perm V) : F π ≤
      if t.map π.toEmbedding ⊆ unchecked then budget else 0 := by
    let d : ℝ := if t.map π.toEmbedding ⊆ unchecked then budget else 0
    have hd : 0 ≤ d := by
      dsimp only [d]
      split
      · exact hBudget
      · exact le_rfl
    calc
      F π ≤ ∑ i, weight π.symm i * d := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by simpa only [Equiv.symm_symm,d] using hMass π.symm i) (hWeight π.symm i)
      _ = (∑ i, weight π.symm i) * d := (Finset.sum_mul _ _ _).symm
      _ ≤ 1*d := mul_le_mul_of_nonneg_right (hSum π.symm) hd
      _ = _ := one_mul _
  have h := highWeightMeasurement_mass_le (V := V) N k hCard t unchecked hSupport hUnchecked budget hBudget F hPoint
  rw [show (∑ π, F π) = ∑ π : Equiv.Perm V, ∑ i, weight π i * mass π i from
    Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (fun π => ∑ i, weight π i * mass π i)] at h
  exact h.trans_eq (mul_comm _ _)

/-- The original physical budget is conserved across ciphertext
refinements. Summing the successive first-high charges therefore uses
one authentication factor per chronological node. -/
theorem originalCCZChronologicalHigh_le {I : Type*} [Fintype I]
    (steps : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (budget high : (k : ℕ) → (Fin k → I) → ℝ)
    (hBudget : ∀ k (p : Fin k → I), (∑ i, budget (k+1) (Fin.snoc p i)) ≤ budget k p)
    (hHigh : ∀ k < steps, ∀ p, high k p ≤ δ * budget k p) :
    (∑ k ∈ Finset.range steps, ∑ p, high k p) ≤ (steps : ℝ) * δ * budget 0 Fin.elim0 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range steps, δ * budget 0 Fin.elim0 := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ p, δ * budget k p := Finset.sum_le_sum fun p _ => hHigh k (Finset.mem_range.mp hk) p
        _ = δ * ∑ p, budget k p := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (joint_outer_history_budget budget hBudget k) hδ
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalChronologicalWeights


set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7400

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms
open scoped Classical

private def cvqcPrivate10_originalVisibleSnocEquiv (A : Type*) (k : ℕ) : ((Fin k → A) × A) ≃ (Fin (k+1) → A) where
  toFun p := Fin.snoc p.1 p.2
  invFun p := (Fin.init p,p (Fin.last k))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => A) p.2 p.1) (Fin.snoc_last (α := fun _ => A) p.2 p.1)
  right_inv := Fin.snoc_init_self

/-- The total clear refinement weights under one fixed original
ciphertext history. Keeping the whole history preserves correlations
among subsequent native commands, pads and retained parent columns. -/
noncomputable def originalCCZSurvivingWeight {A H Code : Type*} [Fintype H]
    (initial : Code → H → ℝ)
    (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ) :
    (k : ℕ) → (Fin k → A) → Code → H → ℝ
  | 0, _, c, a => initial c a
  | k+1, p, c, a =>
    ∑ b, originalCCZSurvivingWeight initial refineAt k (Fin.init p) c b *
      refineAt k (Fin.init p) (p (Fin.last k)) c b a

theorem originalCCZSurvivingWeight_snoc {A H Code : Type*} [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (k : ℕ) (p : Fin k → A) (a : A) (c : Code) (b : H) :
    originalCCZSurvivingWeight initial refineAt (k+1) (Fin.snoc p a) c b =
      ∑ h, originalCCZSurvivingWeight initial refineAt k p c h * refineAt k p a c h b := by
  simp only [originalCCZSurvivingWeight,Fin.init_snoc,Fin.snoc_last]

/-- The clear weights at a fixed ciphertext prefix are nonnegative and
sum to at most one for each code separately. -/
theorem originalCCZSurvivingWeight_subprobability {A H Code : Type*} [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (hInitial : ∀ c, (∀ a, 0 ≤ initial c a) ∧ ∑ a, initial c a ≤ 1)
    (hStep : ∀ k p a c b, (∀ h, 0 ≤ refineAt k p a c b h) ∧ ∑ h, refineAt k p a c b h ≤ 1)
    (k : ℕ) (p : Fin k → A) (c : Code) :
    (∀ a, 0 ≤ originalCCZSurvivingWeight initial refineAt k p c a) ∧
      ∑ a, originalCCZSurvivingWeight initial refineAt k p c a ≤ 1 := by
  induction k with
  | zero => exact hInitial c
  | succ k ih =>
    let q := Fin.init p
    let a := p (Fin.last k)
    obtain ⟨hp,hq⟩ := ih q
    have he : p = Fin.snoc q a := (Fin.snoc_init_self p).symm
    rw [he]
    simp only [originalCCZSurvivingWeight_snoc]
    refine ⟨fun b => Finset.sum_nonneg fun h _ => mul_nonneg (hp h) ((hStep k q a c h).1 b),?_⟩
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun h _ => by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hStep k q a c h).2 (hp h)).trans_eq (mul_one _)).trans hq

/-- At each original node, its literal accepted continuation is the
sum of the still-clean refinement and the first-high contribution at
that cut. This chronological identity keeps the whole output function. -/
theorem originalCCZSurvivingReadout_step {A H Code O : Type*} [Fintype A] [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (read high : (k : ℕ) → (Fin k → A) → Code → H → O → ℝ)
    (k : ℕ) (c : Code)
    (hReplay : ∀ p h o, read k p c h o = high k p c h o +
      ∑ a : A, ∑ b : H, refineAt k p a c h b * read (k+1) (Fin.snoc p a) c b o)
    (o : O) :
    let W := originalCCZSurvivingWeight initial refineAt
    (∑ p, ∑ h, W k p c h * read k p c h o) =
      (∑ p, ∑ h, W k p c h * high k p c h o) +
        ∑ p, ∑ h, W (k+1) p c h * read (k+1) p c h o := by
  intro W
  have hNext (p : Fin k → A) :
      (∑ h : H, W k p c h * (∑ a : A, ∑ b : H, refineAt k p a c h b * read (k+1) (Fin.snoc p a) c b o)) =
        ∑ a : A, ∑ b : H, W (k+1) (Fin.snoc p a) c b * read (k+1) (Fin.snoc p a) c b o := by
    simp only [Finset.mul_sum,originalCCZSurvivingWeight_snoc,W,Finset.sum_mul,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  simp only [hReplay,mul_add,Finset.sum_add_distrib,hNext]
  apply congrArg (_ + ·)
  rw [← (cvqcPrivate10_originalVisibleSnocEquiv A k).sum_comp (fun p => ∑ h, W (k+1) p c h * read (k+1) p c h o),
    Fintype.sum_prod_type]
  rfl

/-- Stop at the first high original node or reach the exact remaining
readout. Both terms still use all of their actual subsequent commands. -/
theorem originalCCZChronologicalReadout_decompose {A H Code O : Type*} [Fintype A] [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (read high : (k : ℕ) → (Fin k → A) → Code → H → O → ℝ)
    (steps : ℕ) (c : Code)
    (hReplay : ∀ k < steps, ∀ p h o, read k p c h o = high k p c h o +
      ∑ a : A, ∑ b : H, refineAt k p a c h b * read (k+1) (Fin.snoc p a) c b o)
    (o : O) :
    let W := originalCCZSurvivingWeight initial refineAt
    (∑ h, initial c h * read 0 Fin.elim0 c h o) =
      (∑ k ∈ Finset.range steps, ∑ p, ∑ h, W k p c h * high k p c h o) +
        ∑ p, ∑ h, W steps p c h * read steps p c h o := by
  intro W
  induction steps with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,zero_add,
      Fintype.sum_unique (fun p : Fin 0 → A => ∑ h, W 0 p c h * read 0 p c h o)]
    rw [Subsingleton.elim (default : Fin 0 → A) Fin.elim0]
    rfl
  | succ steps ih =>
    rw [ih (fun k hk => hReplay k (Nat.lt_succ_of_lt hk)),Finset.sum_range_succ,add_assoc]
    apply congrArg (_ + ·)
    exact originalCCZSurvivingReadout_step initial refineAt read high steps c (hReplay steps (Nat.lt_succ_self _)) o

end QSampVerif.TriorthogonalCCZ

end


