-- Prove2me | solution 1 for HKOT23.GKKT.projectedLS_threshold_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:35:20.053159+00:00
-- url     : https://prove2.me/submissions/27e0f17c-2776-4541-9e02-73f95bdb2768

import Mathlib
import Theorems.hex_8b.hex_53.Thm_HKOT23_GKKT_pls_threshold_le_error
section
set_option autoImplicit false
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT









theorem entry_norm_le_operatorNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  let T := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A
  have he : (T v).ofLp i=A i j := by
    simp [T,v,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,PiLp.single_apply]
  calc
    _ = ‖(T v).ofLp i‖ := congrArg norm he.symm
    _ ≤ ‖T v‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖*‖v‖ := T.le_opNorm v
    _ = ‖A‖ := by simp [T,v,Matrix.l2_opNorm_toEuclideanCLM]

theorem unitaryConjugation_norm {d : ℕ}
    (W : Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖Unitary.conjStarAlgAut ℂ _ W A‖=‖A‖ := by
  simp only [Unitary.conjStarAlgAut_apply,← Unitary.coe_star]
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]









end HKOT23.GKKT

end
set_option autoImplicit false
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ} (L ρ : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ=1)
    (x η : ℝ) (hx : 0 ≤ x)
    (hroot : ∑ i, max 0 (hL.eigenvalues i-x)=1) (herror : ‖L-ρ‖ ≤ η) :
    x ∈ Set.Icc 0 η := by
  let W := hL.eigenvectorUnitary
  let B := Unitary.conjStarAlgAut ℂ _ (star W) ρ
  have hB : B.PosSemidef := by
    simpa only [B,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
      hρ.mul_mul_conjTranspose_same ((star W : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
  have hBtrace : Matrix.trace B=1 := by
    unfold B
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self,Matrix.one_mul,htrace]
  have hsum : (∑ i, (B i i).re)=1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using
      congrArg Complex.re hBtrace
  have hdiag (i : Fin d) : 0 ≤ (B i i).re := (Complex.nonneg_iff.mp hB.diag_nonneg).1
  have hrot : ‖Unitary.conjStarAlgAut ℂ _ (star W) (L-ρ)‖ ≤ η := by
    rw [HKOT23.GKKT.unitaryConjugation_norm]
    exact herror
  have hentry (i : Fin d) : hL.eigenvalues i-(B i i).re ≤ η := by
    have he := (Complex.re_le_norm
      ((Unitary.conjStarAlgAut ℂ _ (star W) (L-ρ)) i i)).trans
      ((HKOT23.GKKT.entry_norm_le_operatorNorm _ i i).trans hrot)
    simpa only [map_sub,show W=hL.eigenvectorUnitary from rfl,
      hL.conjStarAlgAut_star_eigenvectorUnitary,Matrix.sub_apply,Matrix.diagonal_apply_eq,
      Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,Complex.sub_re,Complex.ofReal_re] using he
  exact ⟨hx,HKOT23.GKKT.pls_threshold_le_error hL.eigenvalues (fun i => (B i i).re) x η hdiag hsum hroot hentry⟩
