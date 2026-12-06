-- Prove2me | solution 1 for ScutaruFid.fidelity_unitary_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:49:52.820487+00:00
-- url     : https://prove2.me/submissions/27daaec8-73a7-408e-a4b2-eccb631e950f

import Mathlib
import Definitions.hex_64.hex_73.Def_ScutaruFid_IsDensityOperator
import Definitions.hex_d5.hex_ec.Def_ScutaruFid_fidelity
namespace ScutaruFid

open QAlgorithms.Papers.Independent.Dependency50.P13
open scoped ENNReal InnerProductSpace
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private lemma extParseval {ι : Type*} (B : HilbertBasis ι ℂ K) (x : K) :
    ∑' j, ENNReal.ofReal (‖inner ℂ x (B j)‖ ^ 2) = ENNReal.ofReal (‖x‖^2) := by
  have coeff (j) : (inner ℂ x (B j) * inner ℂ (B j) x).re = ‖inner ℂ x (B j)‖ ^ 2 := by
    nth_rw 1 [←inner_conj_symm (B j) x]; rw [Complex.mul_conj']; norm_cast
  have h := Complex.hasSum_re (B.hasSum_inner_mul_inner x x)
  have hs : HasSum (fun j => ‖inner ℂ x (B j)‖^2) (‖x‖^2) := by
    simp only [coeff,inner_self_eq_norm_sq_to_K] at h
    convert h using 1; norm_cast
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable,hs.tsum_eq]
private lemma traceGram {ι : Type*} (B : HilbertBasis ι ℂ K) (T : K →L[ℂ] K) :
    operatorTrace B (star T * T) = (((∑' i, ENNReal.ofReal (‖T (B i)‖^2)).toReal : ℝ) : ℂ) := by
  unfold operatorTrace
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),Complex.ofReal_tsum]
  apply tsum_congr; intro i
  change inner ℂ (B i) (T.adjoint (T (B i))) = _
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K,ENNReal.toReal_ofReal (sq_nonneg _)]; norm_cast
private lemma traceSwap {ι : Type*} (B : HilbertBasis ι ℂ K) (T : K →L[ℂ] K) :
    operatorTrace B (star T * T) = operatorTrace B (T * star T) := by
  rw [traceGram,←star_star T] ; conv_rhs => rw [star_star (star T),traceGram]
  congr 2
  calc ∑' i, ENNReal.ofReal (‖star (star T) (B i)‖^2) = ∑' i, ∑' j, ENNReal.ofReal (‖inner ℂ (T (B i)) (B j)‖^2) := by simp only [star_star,extParseval]
       _ = ∑' j, ∑' i, ENNReal.ofReal (‖inner ℂ (T (B i)) (B j)‖^2) := ENNReal.tsum_comm
       _ = _ := by apply tsum_congr; intro j; rw [←extParseval B ((star T) (B j))]; apply tsum_congr; intro i; rw [←T.adjoint_inner_right,norm_inner_symm]; rfl

/-- **Axiom F4: unitary invariance of the fidelity.** Scutaru, arXiv:quant-ph/9708013v1, property F4,
p.1: "F4 F(ρ1, ρ2) is invariant under unitary transformations on the state space. Uhlmann's
transition probability for mixed states [4] F(ρ1, ρ2) = [trace(√ρ1 ρ2 √ρ1)^{1/2}]² (1) does
satisfy F1-F4."

For density operators `ρ, σ` on a complex Hilbert space `H` and a unitary `U` on `H`,
`F(UρU*, UσU*) = F(ρ, σ)`, with `F` Uhlmann's fidelity (1) and the trace taken in any Hilbert
basis.

**Formalization Note** Stated on an arbitrary complex Hilbert space; the paper's state space is
`L²(ℝ)`. -/
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (B : HilbertBasis ι ℂ H) (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ρ σ : H →L[ℂ] H) (hρ : IsDensityOperator B ρ)
    (hσ : IsDensityOperator B σ) :
    fidelity B (U * ρ * star U) (U * σ * star U) = fidelity B ρ σ := by
  classical
  let u : unitary (H →L[ℂ] H) := ⟨U,hU⟩
  let F := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u
  have pos (A : H →L[ℂ] H) (h : IsPositive A) : 0 ≤ A := by
    apply (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨h.1,fun x => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,inner_re_symm]; exact h.2 x
  have mapRoot (A : H →L[ℂ] H) (h : 0 ≤ A) : opSqrt (F A) = F (opSqrt A) := by
    apply (CFC.sqrt_eq_iff _ _ (star_right_conjugate_nonneg h U) (star_right_conjugate_nonneg (CFC.sqrt_nonneg A) U)).mpr
    change F (CFC.sqrt A) * F (CFC.sqrt A) = F A
    rw [←map_mul,CFC.sqrt_mul_sqrt_self A h]
  let A := opSqrt ρ * σ * opSqrt ρ
  have ap : 0 ≤ A := conjugate_nonneg_of_nonneg (pos σ hσ.2.1) (CFC.sqrt_nonneg ρ)
  let S := opSqrt (opSqrt A)
  have sad : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (opSqrt A))).star_eq
  have sr : S * S = opSqrt A := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg A)
  unfold fidelity
  change (operatorTrace B (opSqrt (opSqrt (F ρ) * F σ * opSqrt (F ρ)))).re^2 = (operatorTrace B (opSqrt A)).re^2
  rw [mapRoot ρ (pos ρ hρ.2.1),←map_mul,←map_mul,mapRoot A ap]
  suffices ht : operatorTrace B (F (opSqrt A)) = operatorTrace B (opSqrt A) by rw [ht]
  have sw := traceSwap B (U * S)
  have un : star U * U = 1 := hU.1
  have g : star (U*S) * (U*S) = opSqrt A := by rw [star_mul,sad,mul_assoc S (star U),←mul_assoc (star U),un,one_mul,sr]
  have f : (U*S) * star (U*S) = F (opSqrt A) := by change _ = U * opSqrt A * star U; rw [star_mul,sad,←sr]; simp only [mul_assoc]
  rw [g,f] at sw; exact sw.symm

end ScutaruFid
