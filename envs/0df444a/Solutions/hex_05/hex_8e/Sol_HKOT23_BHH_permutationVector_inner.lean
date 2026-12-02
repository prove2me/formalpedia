-- Prove2me | solution 1 for HKOT23.BHH.permutationVector_inner
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:53.064986+00:00
-- url     : https://prove2.me/submissions/695bafd0-e6f3-4398-beb2-deb52b7a4635

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)



theorem inner_vectorized_matrices {I : Type*} [Fintype I]
    (A B : Matrix I I ℂ) :
    inner ℂ (WithLp.toLp 2 (fun z : I × I => A z.1 z.2))
      (WithLp.toLp 2 (fun z : I × I => B z.1 z.2))=Matrix.trace (B*A.conjTranspose) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,Pi.star_apply,
    dotProduct,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply]

theorem permutationOp_conjTranspose (d r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (permutationOp d r σ).conjTranspose=(permutationOp d r σ).transpose := by
  classical
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,permutationOp]













end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)
theorem solution {d : ℕ} (hd : 0 < d) (r : ℕ) (σ π : Equiv.Perm (Fin r)) :
    inner ℂ (HKOT23.BHH.permutationVector d r σ) (HKOT23.BHH.permutationVector d r π)=
      (1/(d:ℝ)^r) • Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose) := by
  let x : EuclideanSpace ℂ ((Fin r → Fin d) × (Fin r → Fin d)) :=
    WithLp.toLp 2 (fun z => permutationOp d r σ z.1 z.2)
  let y : EuclideanSpace ℂ ((Fin r → Fin d) × (Fin r → Fin d)) :=
    WithLp.toLp 2 (fun z => permutationOp d r π z.1 z.2)
  let c : ℝ := (Real.sqrt ((d:ℝ)^r))⁻¹
  change inner ℂ ((c:ℂ) • x) ((c:ℂ) • y)=_
  have hxy : inner ℂ x y=Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose) := by
    rw [← HKOT23.BHH.permutationOp_conjTranspose]
    exact HKOT23.BHH.inner_vectorized_matrices _ _
  have he : (Real.sqrt ((d:ℝ)^r))⁻¹*(Real.sqrt ((d:ℝ)^r))⁻¹=1/(d:ℝ)^r := by
    rw [← mul_inv,← pow_two,Real.sq_sqrt (by positivity),one_div]
  calc
    _ = c • (c • inner ℂ x y) :=
      (inner_smul_real_left x ((c:ℂ) • y) c).trans
        (congrArg (fun z : ℂ => c • z) (inner_smul_real_right x y c))
    _ = (c*c) • Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose) := by
      rw [smul_smul,hxy]
    _ = _ := by rw [show c*c=1/(d:ℝ)^r from he]
