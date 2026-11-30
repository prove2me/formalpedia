-- Prove2me | solution 1 for LeJEPAWorldModel.linear_part_near_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:12:47.249196+00:00
-- url     : https://prove2.me/submissions/2b854e7e-8dcc-4d8d-9bae-b74648de80a7

import Mathlib
import Definitions.hex_4d.hex_3c.Def_LeJEPAWorldModel_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeJEPAWorldModel

theorem _root_.solution (N : ℕ) (ε : ℝ)
    (h : (Fin N → ℝ) → Fin N → ℝ) (hmeas : Measurable h)
    (hL2 : ∀ i, MemLp (fun z => h z i) 2 (stdGaussian N))
    (hmean : ∀ i, ∫ z, h z i ∂stdGaussian N = 0)
    (hwhite : frobNorm (covMat N h - 1) ≤ ε) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      frobNorm (linearPart N h - Q) ≤ ε + nonlinearEnergy N h := by
  classical
  have scalarBound (σ : ℝ) (hs : 0 ≤ σ) : (σ-1)^2 ≤ (σ^2-1)^2 := by
    nlinarith [mul_nonneg (sq_nonneg (σ-1)) (show 0 ≤ σ*(σ+2) by positivity)]
  have frobTrace (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
      Real.sqrt (∑ i, (v i)^2) ≤ ∑ i, v i := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg (fun i _ => hv i), ?_⟩
    rw [pow_two, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)) (hv i)
  let μ := stdGaussian N
  let M := linearPart N h
  have coord (i : Fin N) : MemLp (fun z : Fin N → ℝ => z i) 2 μ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
  have gram (i j : Fin N) : ∫ z, z i * z j ∂μ = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [μ, stdGaussian, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin N) (z : Fin N → ℝ) => z k) μ :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, μ, stdGaussian, integral_eval]
  have mixed (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
      ∫ z, A.mulVec z i * z j ∂μ = A i j := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    · intro k _
      exact ((coord k).integrable_mul (coord j)).const_mul _ 
  have linL2 (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      MemLp (fun z => A.mulVec z i) 2 μ := by
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum Finset.univ (fun k _ => (coord k).const_mul (A i k))
  have orthRes (i j : Fin N) :
      ∫ z, (h z i - M.mulVec z i) * z j ∂μ = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (μ := μ) (f := fun z => h z i * z j) (g := fun z => M.mulVec z i * z j) ((hL2 i).integrable_mul (coord j))
      ((linL2 M i).integrable_mul (coord j)), mixed]
    exact sub_self _
  let r (z : Fin N → ℝ) := h z - M.mulVec z
  have rL2 (i : Fin N) : MemLp (fun z => r z i) 2 μ := (hL2 i).sub (linL2 M i)
  have cross (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      ∫ z, r z i * A.mulVec z i ∂μ = 0 := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    have term (z : Fin N → ℝ) (j : Fin N) :
        r z i * (A i j * z j) = A i j * (r z i * z j) := by ring
    simp_rw [term]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, show ∀ j, ∫ z, r z i * z j ∂μ = 0 from orthRes i,
        mul_zero, Finset.sum_const_zero]
    · intro j _
      exact ((rL2 i).integrable_mul (coord j)).const_mul _
  let R : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ z, r z i * r z j ∂μ
  have diag (i : Fin N) : 0 ≤ R i i := integral_nonneg (fun z => mul_self_nonneg _)
  have traceR : R.trace = nonlinearEnergy N h := by
    change (∑ i, ∫ z, r z i * r z i ∂μ) = ∫ z, ∑ i, (r z i)^2 ∂μ
    rw [integral_finsetSum _ fun i _ => (rL2 i).integrable_sq]
    simp [pow_two]
  have covariance (i j : Fin N) : covMat N h i j = (M * M.transpose) i j + R i j := by
    simp only [covMat, hmean, sub_zero]
    have decomp (z : Fin N → ℝ) : h z i * h z j =
        (r z i * r z j + r z i * M.mulVec z j) +
        (r z j * M.mulVec z i + M.mulVec z i * M.mulVec z j) := by
      dsimp [r]
      ring
    have mixedRow (u v : Fin N) : ∫ z, r z u * M.mulVec z v ∂μ = 0 := by
      let B : Matrix (Fin N) (Fin N) ℝ := fun _ k => M v k
      exact cross B u
    have lin (u v : Fin N) : ∫ z, M.mulVec z u * M.mulVec z v ∂μ = (M*M.transpose) u v := by
      have expand (z : Fin N → ℝ) : M.mulVec z u * M.mulVec z v =
          ∑ k, M v k * (M.mulVec z u * z k) := by
        conv_lhs => rhs; rw [Matrix.mulVec_apply_eq_sum]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [expand]
      rw [integral_finsetSum]
      · simp only [integral_const_mul, mixed, Matrix.mul_apply, Matrix.transpose_apply]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · intro k _
        exact ((linL2 M u).integrable_mul (coord k)).const_mul _
    simp_rw [decomp]
    have intRR : Integrable (fun z => r z i * r z j) μ := (rL2 i).integrable_mul (rL2 j)
    have intRL (u v : Fin N) : Integrable (fun z => r z u * M.mulVec z v) μ :=
      (rL2 u).integrable_mul (linL2 M v)
    have intLL : Integrable (fun z => M.mulVec z i * M.mulVec z j) μ :=
      (linL2 M i).integrable_mul (linL2 M j)
    rw [integral_add (f := fun z => r z i * r z j + r z i * M.mulVec z j)
      (g := fun z => r z j * M.mulVec z i + M.mulVec z i * M.mulVec z j)
      (intRR.add (intRL i j)) ((intRL j i).add intLL),
      integral_add intRR (intRL i j), integral_add (intRL j i) intLL, mixedRow, mixedRow, lin]
    dsimp [R, μ]
    ring
  let v (i : Fin N) := (rL2 i).toLp (fun z => r z i)
  have innerR (i j : Fin N) : inner ℝ (v i) (v j) = R i j := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(rL2 i).coeFn_toLp, (rL2 j).coeFn_toLp] with z hi hj
    change inner ℝ ((v i) z) ((v j) z) = r z i * r z j
    dsimp only [v]
    rw [hi, hj, Real.inner_apply]
  have cauchy (i j : Fin N) : R i j ^ 2 ≤ R i i * R j j := by
    have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v i) (v j)) 2
    simpa only [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, innerR] using cs
  have boundR : frobNorm R ≤ nonlinearEnergy N h := by
    rw [← traceR]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Finset.sum_nonneg fun i _ => diag i, ?_⟩
    change (∑ i, ∑ j, R i j^2) ≤ (∑ i, R i i)^2
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cauchy i j
  letI := Matrix.frobeniusSeminormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  have frob (A : Matrix (Fin N) (Fin N) ℝ) : frobNorm A = ‖A‖ := by
    rw [Matrix.frobenius_norm_def, frobNorm, Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have defect : frobNorm (M*M.transpose-1) ≤ ε + nonlinearEnergy N h := by
    have eq : M*M.transpose-1 = (covMat N h-1)-R := by
      ext i j
      simp only [Matrix.sub_apply, covariance]
      ring
    rw [eq, frob]
    exact (norm_sub_le _ _).trans (add_le_add ((frob _).symm.le.trans hwhite)
      ((frob _).symm.le.trans boundR))
  suffices polar : ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ,
      frobNorm (M-Q) ≤ frobNorm (M*M.transpose-1) by
    obtain ⟨Q, hQ, hMQ⟩ := polar
    exact ⟨Q, hQ, hMQ.trans defect⟩
  have trF (A : Matrix (Fin N) (Fin N) ℝ) : frobNorm A = Real.sqrt (A * A.transpose).trace := by
    simp [frobNorm, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  have leftF (A B : Matrix (Fin N) (Fin N) ℝ) (ha : A.transpose * A = 1) :
      frobNorm (A*B) = frobNorm B := by
    rw [trF, trF, Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, ← Matrix.mul_assoc A.transpose, ha, one_mul]
  have rightF (A B : Matrix (Fin N) (Fin N) ℝ) (hb : B * B.transpose = 1) :
      frobNorm (A*B) = frobNorm A := by
    rw [trF, trF, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hb, one_mul]
  have herm : (M*M.transpose).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  let U : Matrix (Fin N) (Fin N) ℝ := herm.eigenvectorUnitary
  have hu : U ∈ Matrix.orthogonalGroup (Fin N) ℝ := herm.eigenvectorUnitary.property
  have u1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hu
  have u2 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hu
  let B : Matrix (Fin N) (Fin N) ℝ := U.transpose * M
  let d := herm.eigenvalues
  have BB : B * B.transpose = Matrix.diagonal d := by
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc U.transpose M]
    have H := herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at H
    exact H
  let row (i : Fin N) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (B i)
  have prod (i j : Fin N) : inner ℝ (row i) (row j) = Matrix.diagonal d j i := by
    simpa [row, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply] using
      congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A j i) BB
  let s (i : Fin N) := ‖row i‖
  have sd (i : Fin N) : s i ^ 2 = d i := by
    simpa [s, real_inner_self_eq_norm_sq] using prod i i
  let good : Set (Fin N) := {i | s i ≠ 0}
  let w (i : Fin N) := (s i)⁻¹ • row i
  have onb : Orthonormal ℝ (good.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ ((s i)⁻¹ • row i) ((s j)⁻¹ • row j) = _
    rw [real_inner_smul_left, real_inner_smul_right, prod]
    by_cases e : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, ← sd, if_pos rfl]
      field_simp [show s i ≠ 0 from i.property] <;> simp
    · have ne : (j : Fin N) ≠ i := fun h => e (Subtype.ext h.symm)
      simp [Matrix.diagonal_apply, ne, e]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N)) onb
  have scale (i : Fin N) : s i • b i = row i := by
    by_cases hi : s i = 0
    · have hz : row i = 0 := norm_eq_zero.mp hi
      simp [hi, hz]
    · rw [hb i hi]
      simp [w, smul_smul, hi]
  let V : Matrix (Fin N) (Fin N) ℝ := fun i j => b i j
  have vv : V * V.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    simpa [V, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, eq_comm] using b.inner_eq_ite j i
  have bv : B = Matrix.diagonal s * V := by
    ext i j
    rw [Matrix.diagonal_mul]
    simpa [V, row] using
      (congrArg (fun x : EuclideanSpace ℝ (Fin N) => x j) (scale i)).symm
  have fac : M = U * B := by rw [show U * B = U * (U.transpose * M) from rfl, ← Matrix.mul_assoc, u1, one_mul]
  refine ⟨U * V, (Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, vv, one_mul, u1]
  have h1 : M - U*V = U * ((Matrix.diagonal s - 1)*V) := by
    rw [Matrix.sub_mul, one_mul, ← bv, Matrix.mul_sub, ← fac]
  have h2 : M*M.transpose-1 = U * (Matrix.diagonal d - 1) * U.transpose := by
    rw [← BB, Matrix.mul_sub, mul_one, Matrix.sub_mul, u1,
      ← Matrix.mul_assoc, ← fac, Matrix.mul_assoc M, ← Matrix.transpose_mul, ← fac]
  rw [h1, h2, leftF _ _ u2, rightF _ _ vv, rightF _ _ (by simpa using u2), leftF _ _ u2]
  have diagF (a : Fin N → ℝ) : frobNorm (Matrix.diagonal a - 1) =
      Real.sqrt (∑ i, (a i - 1)^2) := by
    rw [← Matrix.diagonal_one', Matrix.diagonal_sub]
    simp [frobNorm, Matrix.diagonal_apply, ite_pow]
  rw [diagF, diagF]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => by simpa only [sd] using scalarBound (s i) (norm_nonneg _)

end LeJEPAWorldModel
