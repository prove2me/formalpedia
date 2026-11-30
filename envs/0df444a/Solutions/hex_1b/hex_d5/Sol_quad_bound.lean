-- Prove2me | solution 1 for quad_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:49.231306+00:00
-- url     : https://prove2.me/submissions/d1158654-d8da-44d2-a3b4-16269b405322

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {j : ℕ} (μ' : Fin j → ℝ) {ν η : ℝ} (hν : 0 < ν) (hμν : ∀ i, ν ≤ μ' i) (hη : 0 ≤ η)
    (E M : Fin j → Fin j → ℝ)
    (hE : ∀ i l, |E i l - if i = l then μ' i else 0| ≤ η)
    (hM : ∀ i l, |M i l - if i = l then μ' i ^ 2 else 0| ≤ η) (c : Fin j → ℝ) :
    ∑ i, ∑ l, c i * c l * E i l ≤ (∑ i, c i ^ 2 * μ' i ^ 2) / ν + η * j * ∑ i, c i ^ 2 ∧
    (∑ i, c i ^ 2 * μ' i ^ 2) - η * j * ∑ i, c i ^ 2 ≤ ∑ i, ∑ l, c i * c l * M i l ∧
    ν ^ 2 * ∑ i, c i ^ 2 ≤ ∑ i, c i ^ 2 * μ' i ^ 2 := by
  classical
  have hcs : (∑ i, |c i|) ^ 2 ≤ j * ∑ i, c i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin j))) (f := fun i => |c i|)
    simpa [sq_abs] using this
  have herr : ∀ (X : Fin j → Fin j → ℝ) (d : Fin j → ℝ),
      (∀ i l, |X i l - if i = l then d i else 0| ≤ η) →
      |∑ i, ∑ l, c i * c l * X i l - ∑ i, c i ^ 2 * d i| ≤ η * j * ∑ i, c i ^ 2 := by
    intro X d hX
    have e : ∑ i, ∑ l, c i * c l * X i l - ∑ i, c i ^ 2 * d i =
        ∑ i, ∑ l, c i * c l * (X i l - if i = l then d i else 0) := by
      have : ∀ i, c i ^ 2 * d i = ∑ l, c i * c l * (if i = l then d i else 0) := fun i => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
      simp_rw [this, ← Finset.sum_sub_distrib, mul_sub]
    rw [e]
    calc |∑ i, ∑ l, c i * c l * (X i l - if i = l then d i else 0)|
        ≤ ∑ i, ∑ l, |c i| * |c l| * η := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hX i l) (by positivity)
      _ = η * (∑ i, |c i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ η * (j * ∑ i, c i ^ 2) := mul_le_mul_of_nonneg_left hcs hη
      _ = η * j * ∑ i, c i ^ 2 := by ring
  have hE' := herr E μ' hE
  have hM' := herr M (fun i => μ' i ^ 2) hM
  have h1 : ∑ i, c i ^ 2 * μ' i ≤ (∑ i, c i ^ 2 * μ' i ^ 2) / ν := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [le_div_iff₀ hν]
    have := hμν i
    have h0 : 0 ≤ c i ^ 2 * μ' i := mul_nonneg (sq_nonneg _) (hν.le.trans this)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · linarith [le_abs_self (∑ i, ∑ l, c i * c l * E i l - ∑ i, c i ^ 2 * μ' i)]
  · linarith [neg_abs_le (∑ i, ∑ l, c i * c l * M i l - ∑ i, c i ^ 2 * μ' i ^ 2)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hμν i
    have : ν ^ 2 ≤ μ' i ^ 2 := pow_le_pow_left₀ hν.le this 2
    nlinarith [sq_nonneg (c i)]
