-- Prove2me | solution 1 for DCPFourierNoGo.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:15:30.419549+00:00
-- url     : https://prove2.me/submissions/6cc6a5a5-a664-40bc-9176-b1f559d4b5f5

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_60.hex_2e.Thm_TraceNormSeminorm_traceNorm_sum_le
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul

open Matrix
open scoped MatrixOrder ComplexOrder

/-- The two published trace-norm functionals agree: `Tr √(M†M)` with the nonunital square root
equals `Tr (cfc Real.sqrt (M†M))`, since `M†M ≥ 0`. -/
private lemma wilde_eq_qalg {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  unfold WildeQIT.traceNorm QAlgorithms.traceNorm
  have h0 : (0 : Matrix ι ι ℂ) ≤ Mᴴ * M := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

/-- A convex combination of real numbers is at most their maximum. -/
private lemma sum_mul_le_sup' {X : Type} [Fintype X] [Nonempty X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (f : X → ℝ) :
    ∑ x, p x * f x ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  calc ∑ x, p x * f x ≤ ∑ x, p x * Finset.univ.sup' Finset.univ_nonempty f := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ x)) (hp x)
    _ = Finset.univ.sup' Finset.univ_nonempty f := by rw [← Finset.sum_mul, hp1, one_mul]

/-- Convexity of the trace norm. -/
private lemma traceNorm_convex {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (A : X → Matrix ι ι ℂ) :
    WildeQIT.traceNorm (∑ x, (p x : ℂ) • A x) ≤ ∑ x, p x * WildeQIT.traceNorm (A x) := by
  rw [wilde_eq_qalg]
  calc QAlgorithms.traceNorm (∑ x, (p x : ℂ) • A x)
      ≤ ∑ x, QAlgorithms.traceNorm ((p x : ℂ) • A x) :=
        TraceNormSeminorm.traceNorm_sum_le _ _
    _ = ∑ x, p x * WildeQIT.traceNorm (A x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [TraceNormSeminorm.traceNorm_smul, wilde_eq_qalg, Complex.norm_real,
        Real.norm_of_nonneg (hp x)]

/-- **Lemma 3.3** (norm of an average; arXiv:2609.40062v1, p. 7). Let `X` be a finite nonempty
set, `(p_x)_{x ∈ X}` a probability distribution and `(A_x)_{x ∈ X}` operators on the same
finite-dimensional space. Then
`‖Σ_x p_x A_x‖₁ ≤ Σ_x p_x ‖A_x‖₁ ≤ max_x ‖A_x‖₁`,
and, in particular, for any two families of quantum states `(ρ_x)`, `(σ_x)`,
`½‖Σ_x p_x ρ_x − Σ_x p_x σ_x‖₁ ≤ max_x ½‖ρ_x − σ_x‖₁`. -/
theorem solution {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (A : X → Matrix ι ι ℂ) :
    WildeQIT.traceNorm (∑ x, (p x : ℂ) • A x) ≤ ∑ x, p x * WildeQIT.traceNorm (A x) ∧
    ∑ x, p x * WildeQIT.traceNorm (A x) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x => WildeQIT.traceNorm (A x)) ∧
    ∀ ρ σ : X → Matrix ι ι ℂ, (∀ x, WildeQIT.IsDensityOperator (ρ x)) →
      (∀ x, WildeQIT.IsDensityOperator (σ x)) →
      (1 / 2 : ℝ) * WildeQIT.traceNorm (∑ x, (p x : ℂ) • ρ x - ∑ x, (p x : ℂ) • σ x) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun x => (1 / 2 : ℝ) * WildeQIT.traceNorm (ρ x - σ x)) := by
  refine ⟨traceNorm_convex p hp A, sum_mul_le_sup' p hp hp1 _, ?_⟩
  intro ρ σ _ _
  have hsub : ∑ x, (p x : ℂ) • ρ x - ∑ x, (p x : ℂ) • σ x = ∑ x, (p x : ℂ) • (ρ x - σ x) := by
    rw [← Finset.sum_sub_distrib]
    simp [smul_sub]
  rw [hsub]
  calc (1 / 2 : ℝ) * WildeQIT.traceNorm (∑ x, (p x : ℂ) • (ρ x - σ x))
      ≤ (1 / 2) * ∑ x, p x * WildeQIT.traceNorm (ρ x - σ x) :=
        mul_le_mul_of_nonneg_left (traceNorm_convex p hp _) (by norm_num)
    _ = ∑ x, p x * ((1 / 2) * WildeQIT.traceNorm (ρ x - σ x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring
    _ ≤ _ := sum_mul_le_sup' p hp hp1 _
