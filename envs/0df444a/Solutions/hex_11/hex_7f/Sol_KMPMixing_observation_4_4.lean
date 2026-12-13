-- Prove2me | solution 1 for KMPMixing.observation_4_4
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-12T23:02:39.322294+00:00
-- url     : https://prove2.me/submissions/bf514155-f2f3-4ede-bc5c-1631715836b0

import Theorems.hex_c2.hex_20.Thm_KMPMixing_remark_4_3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
open scoped BigOperators

open KMPMixing

noncomputable section

private theorem matrixPathExpansion {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Fin k → Matrix α α ℝ) (x y : α) :
    (List.ofFn S).prod x y = ∑ z : Fin k → α,
      (∏ i : Fin k, S i ((Fin.cons (α := fun _ => α) x z) i.castSucc) (z i)) *
        (1 : Matrix α α ℝ) ((Fin.cons (α := fun _ => α) x z) (Fin.last k)) y := by
  classical
  induction k generalizing x with
  | zero =>
    simp
    rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => α)) _ _
    rintro ⟨a, z⟩
    have endpoint :
        Fin.cons (α := fun _ => α) x (Fin.cons (α := fun _ => α) a z) (Fin.last (k+1)) =
          Fin.cons (α := fun _ => α) a z (Fin.last k) := by
      change Fin.cons (α := fun _ => α) x (Fin.cons (α := fun _ => α) a z) (Fin.last k).succ = _
      rw [Fin.cons_succ]
    simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.castSucc_succ, mul_assoc]
    exact Or.inl (Or.inl (congrArg (fun u : α => (1 : Matrix α α ℝ) u y) endpoint.symm))

private theorem unitCube_integral_prod {k : ℕ} (f : Fin k → ℝ → ℝ) :
    (∫ ps in Icc (0 : Fin k → ℝ) 1, ∏ s, f s (ps s)) =
      ∏ s, ∫ p in (0 : ℝ)..1, f s p := by
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp only [Pi.zero_apply, Pi.one_apply, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private def labelLift {d t : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin t → Fin d) (Fin t → Fin d) ℝ :=
  fun x y => ∏ l, M (x l) (y l)

private theorem labelLift_one {d t : ℕ} :
    labelLift (d := d) (t := t) 1 = 1 := by
  ext x y
  simp [labelLift, Matrix.one_apply, Fintype.prod_boole, funext_iff]

private theorem labelLift_mul {d t : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    labelLift (t := t) (A * B) = labelLift A * labelLift B := by
  ext x y
  simp only [labelLift, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem labelLift_list_prod {d t : ℕ} (L : List (Matrix (Fin d) (Fin d) ℝ)) :
    labelLift (t := t) L.prod = (L.map (labelLift (t := t))).prod := by
  induction L with
  | nil => simp [labelLift_one]
  | cons A L ih => simp [labelLift_mul, ih]

private theorem continuous_labelLift_auxMatrix {d t : ℕ} (a b : Fin d) (x y : Fin t → Fin d) :
    Continuous (fun p : ℝ => labelLift (auxMatrix a b p) x y) := by
  unfold labelLift
  apply continuous_finsetProd
  intro l _
  by_cases h : x l = a ∨ x l = b
  · simp only [auxMatrix, if_pos h]
    by_cases ha : y l = a
    · simp only [if_pos ha]
      fun_prop
    · simp only [if_neg ha]
      by_cases hb : y l = b
      · simp only [if_pos hb]
        exact continuous_const.sub continuous_id
      · simp only [if_neg hb]
        exact continuous_const
  · simpa only [auxMatrix, if_neg h] using
      (continuous_const : Continuous (fun _ : ℝ => if x l = y l then (1 : ℝ) else 0))

private theorem finite_average_power {α β : Type*} [Fintype α] [DecidableEq α]
    (E : Finset β) (w : ℝ) (M : Matrix α α ℝ) (A : β → Matrix α α ℝ)
    (hM : ∀ a b, M a b = w * ∑ e ∈ E, A e a b)
    (k : ℕ) (x y : α) :
    (M ^ k) x y = w ^ k * ∑ es ∈ Fintype.piFinset (fun _ : Fin k => E),
      (List.ofFn fun s => A (es s)).prod x y := by
  classical
  let prev (z : Fin k → α) (s : Fin k) := Fin.cons (α := fun _ => α) x z s.castSucc
  let stop (z : Fin k → α) := (1 : Matrix α α ℝ) (Fin.cons (α := fun _ => α) x z (Fin.last k)) y
  let paths := Fintype.piFinset (fun _ : Fin k => E)
  let weight (es : Fin k → β) (z : Fin k → α) := ∏ s, A (es s) (prev z s) (z s)
  have expand (z : Fin k → α) :
      (∏ s, M (prev z s) (z s)) = w ^ k * ∑ es ∈ paths, weight es z := by
    simp only [hM, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_univ_sum]
  calc
    (M ^ k) x y = ∑ z : Fin k → α, (∏ s, M (prev z s) (z s)) * stop z := by
      simpa only [List.ofFn_const, List.prod_replicate] using
        (matrixPathExpansion (fun _ : Fin k => M) x y)
    _ = ∑ z, (w ^ k * ∑ es ∈ paths, weight es z) * stop z := by simp_rw [expand]
    _ = w ^ k * ∑ z, ∑ es ∈ paths, weight es z * stop z := by
      simp only [mul_assoc, Finset.mul_sum, Finset.sum_mul]
    _ = w ^ k * ∑ es ∈ paths, ∑ z, weight es z * stop z := by rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro es _
      exact (matrixPathExpansion (fun s => A (es s)) x y).symm

private theorem cube_matrix_product {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (A : Fin k → ℝ → Matrix α α ℝ) (hc : ∀ s a b, Continuous fun p => A s p a b)
    (x y : α) :
    (∫ ps in Set.Icc (0 : Fin k → ℝ) 1, (List.ofFn fun s => A s (ps s)).prod x y) =
      (List.ofFn fun s => Matrix.of (fun a b => ∫ p in (0 : ℝ)..1, A s p a b)).prod x y := by
  classical
  let prev (z : Fin k → α) (s : Fin k) := Fin.cons (α := fun _ => α) x z s.castSucc
  let stop (z : Fin k → α) := (1 : Matrix α α ℝ) (Fin.cons (α := fun _ => α) x z (Fin.last k)) y
  let f (z : Fin k → α) (s : Fin k) (p : ℝ) := A s p (prev z s) (z s)
  let cube := Set.Icc (0 : Fin k → ℝ) 1
  calc
    _ = ∫ ps in cube, ∑ z : Fin k → α, (∏ s, f z s (ps s)) * stop z := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro ps _
      exact matrixPathExpansion (fun s => A s (ps s)) x y
    _ = ∑ z : Fin k → α, ∫ ps in cube, (∏ s, f z s (ps s)) * stop z := by
      apply MeasureTheory.integral_finsetSum
      intro z _
      have h : Continuous (fun ps : Fin k → ℝ => ∏ s, f z s (ps s)) :=
        continuous_finsetProd _ fun s _ => (hc s (prev z s) (z s)).comp (continuous_apply s)
      exact (h.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    _ = ∑ z : Fin k → α, (∏ s, ∫ p in (0 : ℝ)..1, f z s p) * stop z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [MeasureTheory.integral_mul_const]
      exact congrArg (· * stop z) (unitCube_integral_prod (f z))
    _ = _ := (matrixPathExpansion
      (fun s => Matrix.of (fun a b => ∫ p in (0 : ℝ)..1, A s p a b)) x y).symm

/-- **Observation 4.4** (arXiv:2609.38044, p.20 (PDF p.22)). Conditional on the edges
`{i_s, j_s}_{1≤s≤k}` and the parameters `{p_s}_{1≤s≤k}`, a particle initially at `i` has law
`q_i^{(k)} = e_i · B_k` after `k` steps, and the labeled configuration has the product law
`μ_k = ⊗_{ℓ=1}^t q^{(k)}_{x^{(0)}_ℓ}`. Averaging over the auxiliary randomness, for every
`y ∈ Ω_G`,
`M^k_LKMP(x^{(0)}, y) = E_{{i_s,j_s}, {p_s}}[μ_k(y)] = E[∏_{ℓ=1}^t B_k(x^{(0)}_ℓ, y_ℓ)]`.

**Formalization Note** `μ_k(y) = ∏_ℓ q^{(k)}_{x^{(0)}_ℓ}(y_ℓ) = ∏_ℓ B_k(x^{(0)}_ℓ, y_ℓ)`. The
expectation `auxExpect` takes one independent uniform edge and one independent `Unif[0,1]`
parameter per step. Standing assumptions of §4 (`G` connected, `d ≥ 2`, `t` positive) are
hypotheses. -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (hG : G.Connected) (t : ℕ) (ht : 0 < t) (k : ℕ) (x₀ y : Fin t → Fin d) :
    (labeledChain G t ^ k) x₀ y =
      auxExpect G k (fun es ps => ∏ ℓ, auxProd es ps (x₀ ℓ) (y ℓ)) := by
  classical
  let T (e : Fin d × Fin d) (p : ℝ) := labelLift (t := t) (auxMatrix e.1 e.2 p)
  let B (e : Fin d × Fin d) : Matrix (Fin t → Fin d) (Fin t → Fin d) ℝ :=
    fun a b => ∫ p in (0 : ℝ)..1, T e p a b
  have step (a b : Fin t → Fin d) :
      labeledChain G t a b = ((edgePairs G).card : ℝ)⁻¹ * ∑ e ∈ edgePairs G, B e a b :=
    remark_4_3 hd G hG t ht a b
  rw [finite_average_power (edgePairs G) _ _ B step k x₀ y, auxExpect]
  apply congrArg (((edgePairs G).card : ℝ)⁻¹ ^ k * ·)
  apply Finset.sum_congr rfl
  intro es _
  calc
    _ = ∫ ps in Set.Icc (0 : Fin k → ℝ) 1,
          (List.ofFn fun s => T (es s) (ps s)).prod x₀ y :=
      (cube_matrix_product (fun s p => T (es s) p)
        (fun s a b => continuous_labelLift_auxMatrix (es s).1 (es s).2 a b) x₀ y).symm
    _ = _ := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro ps _
      have h := labelLift_list_prod (t := t) (List.ofFn fun s => auxMatrix (es s).1 (es s).2 (ps s))
      rw [List.map_ofFn] at h
      exact congrArg (fun C : Matrix (Fin t → Fin d) (Fin t → Fin d) ℝ => C x₀ y) h.symm

end
