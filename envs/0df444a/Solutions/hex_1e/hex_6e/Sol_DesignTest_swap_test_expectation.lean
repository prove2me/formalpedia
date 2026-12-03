-- Prove2me | solution 1 for DesignTest.swap_test_expectation
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:45:07.616759+00:00
-- url     : https://prove2.me/submissions/fef5d2a1-bd92-472d-a6d4-eb399addb7e9

import Definitions.hex_04.hex_ed.Def_DesignTest_momentDist
import Definitions.hex_46.hex_b5.Def_DesignTest_empFrame
import Definitions.hex_ea.hex_f9.Def_QLocalCert_swapOp
open DesignTest Matrix
private lemma unitNorm {d} (u : PureVec d) : ‖u.val‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using u.property
private lemma cross {d t : ℕ} (u v : PureVec d) :
    (∑ w : Fin t → Fin d, ∏ k, u.val (w k) * star (v.val (w k))) =
    (inner ℂ v.val u.val)^t := by
  rw [← Fintype.sum_pow (fun i : Fin d => u.val i * star (v.val i)) t]
  rfl
private lemma traceTensor {d t} (u : PureVec d) : (tensorPow u t).trace = 1 := by
  change (∑ w : Fin t → Fin d, ∏ k, u.val (w k) * star (u.val (w k))) = 1
  rw [cross u u, inner_self_eq_norm_sq_to_K, unitNorm]
  simp
private lemma flipTrace {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    ((QLocalCert.swapOp I) * (kronecker A B)).trace =
    ∑ i, ∑ j, A j i * B i j := by
  classical
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : I × I, (if i = k.2 ∧ j = k.1 then (1:ℂ) else 0) * (A k.1 i * B k.2 j)) = _
  rw [Fintype.sum_prod_type]
  simp [ite_mul, Finset.sum_ite_irrel, and_comm, ite_and]
theorem solution (d t : ℕ) (hd : 2 ≤ d) (ht : 1 ≤ t) (ψ ϕ : PureVec d) :
    let ρ := Matrix.kronecker (tensorPow ψ t) (tensorPow ϕ t)
    0 ≤ (Matrix.trace (QLocalCert.symProj (Fin t → Fin d) * ρ)).re ∧ 0 ≤ (Matrix.trace (QLocalCert.antisymProj (Fin t → Fin d) * ρ)).re ∧
      (Matrix.trace (QLocalCert.symProj (Fin t → Fin d) * ρ)).re + (Matrix.trace (QLocalCert.antisymProj (Fin t → Fin d) * ρ)).re = 1 ∧
      (Matrix.trace (QLocalCert.symProj (Fin t → Fin d) * ρ)).re - (Matrix.trace (QLocalCert.antisymProj (Fin t → Fin d) * ρ)).re =
        overlapPow t ψ ϕ := by
  classical
  dsimp only
  let ρ := Matrix.kronecker (tensorPow ψ t) (tensorPow ϕ t)
  have h1 : ρ.trace = 1 := by simp [ρ, Matrix.trace_kronecker, traceTensor]
  have h2 : ((QLocalCert.swapOp _)*ρ).trace = (overlapPow t ψ ϕ : ℂ) := by
    rw [flipTrace]
    calc
      _ = (∑ i : Fin t → Fin d, ∏ k, ϕ.val (i k) * star (ψ.val (i k))) *
          (∑ j : Fin t → Fin d, ∏ k, ψ.val (j k) * star (ϕ.val (j k))) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            simp only [tensorPow, Matrix.of_apply, ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro k _
            ring
      _ = _ := by
        rw [cross, cross, ← mul_pow, ← inner_conj_symm ϕ.val ψ.val]
        change ((inner ℂ ψ.val ϕ.val) * (starRingEnd ℂ) (inner ℂ ψ.val ϕ.val)) ^ t = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [overlapPow, pow_mul]
  have ub : overlapPow t ψ ϕ ≤ 1 := by
    apply pow_le_one₀ (norm_nonneg _)
    simpa [unitNorm] using norm_inner_le_norm ψ.val ϕ.val (𝕜 := ℂ)
  have lb : 0 ≤ overlapPow t ψ ϕ := by unfold overlapPow; positivity
  change 0 ≤ ((QLocalCert.symProj _)*ρ).trace.re ∧ _
  simp only [show Matrix.kronecker (tensorPow ψ t) (tensorPow ϕ t) = ρ from rfl]
  simp only [QLocalCert.symProj, QLocalCert.antisymProj, Matrix.smul_mul, Matrix.add_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
    h1, h2, smul_eq_mul]
  norm_num [Complex.mul_re, Complex.div_re, Complex.normSq_apply] <;> repeat' apply And.intro
  all_goals linarith
