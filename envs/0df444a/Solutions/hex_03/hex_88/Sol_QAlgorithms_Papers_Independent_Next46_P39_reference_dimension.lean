-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.reference_dimension
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T11:37:39.488923+00:00
-- url     : https://prove2.me/submissions/c45d14f2-b54b-4b56-954e-60e37691d885
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_63.hex_a5.Thm_QAlgorithms_Papers_Independent_Next46_P39_ancilla_likelihood
import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]


theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) :
    0 < referenceThreshold R ∧
    (∀ n, 0 < n →
      ((∀ s, R.d s ≤ R.m s * n) ↔ referenceThreshold R ≤ n)) ∧
    (∀ n, 0 < n →
      (AssistedMaximum R n (∑ s, ((R.d s) ^ 2 : ℕ)) ↔ referenceThreshold R ≤ n)) := by
  have cut (n : ℕ) : (∀ s, R.d s ≤ R.m s * n) ↔ referenceThreshold R ≤ n := by
    simp only [referenceThreshold,Finset.sup_le_iff,Finset.mem_univ,true_implies,Nat.ceil_le]
    apply forall_congr'
    intro s
    rw [div_le_iff₀ (by exact_mod_cast R.m_pos s),mul_comm]
    exact_mod_cast Iff.rfl
  refine ⟨?_,fun n _ => cut n,fun n hn => ?_⟩
  · by_contra! h
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    have hl := (cut 0).mpr h s
    rw [mul_zero] at hl
    exact (R.d_pos s).not_ge hl
  obtain ⟨hm,_,hs⟩ := ancilla_likelihood _finite _lie R n hn
  rw [← cut]
  constructor
  · intro h s
    obtain ⟨ψ,Ξ,hψ,hΞ,he⟩ := h.2
    have hp : QAlgorithms.IsDensityMatrix (QAlgorithms.pureDensity ψ) := by
      refine ⟨Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp ψ),?_⟩
      have hi := inner_self_eq_one_of_norm_eq_one (𝕜:=ℂ) hψ
      rw [PiLp.inner_apply] at hi
      simp only [PiLp.inner_apply,RCLike.inner_apply] at hi
      simpa only [Matrix.trace,Matrix.diag_apply,QAlgorithms.pureDensity,Matrix.of_apply,mul_comm] using hi
    have le := hm.1 _ _ hp hΞ
    rw [he] at le
    by_contra! hl
    have lt : assistedCeiling R n < ∑ a, (R.d a)^2 := by
      unfold assistedCeiling
      simp only [sq]
      exact Finset.sum_lt_sum (fun a _ => Nat.mul_le_mul_left _ (min_le_left _ _))
        ⟨s,Finset.mem_univ s,Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (min_le_right _ _) hl) (R.d_pos s)⟩
    exact lt.not_ge (by exact_mod_cast le)
  · intro h
    rw [hs h] at hm
    simpa only [Nat.cast_sum] using hm
