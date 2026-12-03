-- Prove2me | solution 1 for HKOT23.BHH.permutationChainFrame_gram
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:23.185792+00:00
-- url     : https://prove2.me/submissions/f6899de3-6e43-498e-9a68-039cd09238c4

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)



theorem tensorVector_inner {I : Type*} [Fintype I]
    (v w : EuclideanSpace ℂ I) (n : ℕ) :
    inner ℂ (tensorVector v n) (tensorVector w n)=(inner ℂ v w)^n := by
  classical
  change (∑ x : Fin n → I,(∏ j,w.ofLp (x j))*star (∏ j,v.ofLp (x j)))=
    (∑ x : I,w.ofLp x*star (v.ofLp x))^n
  simp_rw [star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.sum_pow (fun a => w.ofLp a*star (v.ofLp a)) n).symm



theorem permutationOp_chain_entry (d r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (π : Equiv.Perm (Fin r))
    (x : Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) :
    permutationOp (d^n) r π (chainWordPairEquiv d r n e x).1
      (chainWordPairEquiv d r n e x).2=
        ∏ j,permutationOp d r π (x j).1 (x j).2 := by
  classical
  have he : (chainWordPairEquiv d r n e x).1=
      (chainWordPairEquiv d r n e x).2 ∘ π.symm ↔
      ∀ j,(x j).1=(x j).2 ∘ π.symm := by
    constructor
    · intro h j
      funext a
      have ha := congrArg (fun f => e (f a) j) h
      simpa [chainWordPairEquiv,Function.comp_def] using ha
    · intro h
      funext a
      change e.symm (fun j => (x j).1 a)=e.symm (fun j => (x j).2 (π.symm a))
      exact congrArg e.symm (funext (fun j => congrFun (h j) a))
  simp only [permutationOp,Fintype.prod_boole,he]
  split_ifs <;> rfl

theorem permutationVector_chain_entry {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (π : Equiv.Perm (Fin r))
    (x : Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) :
    (permutationVector (d^n) r π).ofLp (chainWordPairEquiv d r n e x)=
      (tensorVector (permutationVector d r π) n).ofLp x := by
  have hs : Real.sqrt (((d^n:ℕ):ℝ)^r)=(Real.sqrt ((d:ℝ)^r))^n := by
    rw [Nat.cast_pow,← pow_mul, Nat.mul_comm n r,pow_mul]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [pow_right_comm (Real.sqrt ((d:ℝ)^r)) n 2,Real.sq_sqrt (by positivity)]
  simp only [permutationVector,tensorVector,WithLp.ofLp_smul,WithLp.ofLp_toLp,
    Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  simp only [Finset.card_univ,Fintype.card_fin,hs,← inv_pow,Complex.ofReal_pow]
  rw [permutationOp_chain_entry]

/-- The chain Gram matrix is exactly the full-dimension Gram matrix;
the norm of its entries is the nth power of the one-site overlap. -/
theorem permutationVector_chain_inner {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (σ π : Equiv.Perm (Fin r)) :
    inner ℂ (permutationVector (d^n) r σ) (permutationVector (d^n) r π)=
      (inner ℂ (permutationVector d r σ) (permutationVector d r π))^n := by
  classical
  rw [← tensorVector_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  rw [← Equiv.sum_comp (chainWordPairEquiv d r n e)]
  simp only [permutationVector_chain_entry hd]

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)
theorem solution {d : ℕ} (hd : 0 < d) (r n : ℕ) :
    (HKOT23.BHH.permutationChainFrameMatrix d r n).conjTranspose*HKOT23.BHH.permutationChainFrameMatrix d r n=
      HKOT23.BHH.permutationGramMatrix (d^n) r := by
  classical
  ext σ π
  have hi := HKOT23.BHH.permutationVector_chain_inner hd r n (HKOT23.BHH.chainDimensionEquiv d n) σ π
  rw [← HKOT23.BHH.tensorVector_inner] at hi
  change (∑ x,star ((HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector d r σ) n).ofLp x)*
    (HKOT23.BHH.tensorVector (HKOT23.BHH.permutationVector d r π) n).ofLp x)=_
  rw [show HKOT23.BHH.permutationGramMatrix (d^n) r σ π=inner ℂ
    (HKOT23.BHH.permutationVector (d^n) r σ) (HKOT23.BHH.permutationVector (d^n) r π) from rfl,hi]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro x _
  ring
