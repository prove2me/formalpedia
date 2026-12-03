-- Prove2me | solution 1 for HKOT23.GKKT.integrable_uniformLaw_continuous
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:52.600416+00:00
-- url     : https://prove2.me/submissions/19706401-409c-41f5-a369-1cea28d14bef

import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23





set_option backward.isDefEq.respectTransparency false in
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star v.ofLp)*A) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    Matrix.of_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HKOT23

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pure_trace_pairing_nonneg {d : ℕ} (v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*A)).re := by
  rw [HKOT23.trace_vecMulVec_mul,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v.ofLp)).1





end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)



theorem continuous_outer_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun v : Fin d → ℂ => Matrix.trace (outer v*A)) := by
  simp only [outer,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  fun_prop







end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)






/-- Continuous observables are integrable under the pure-state Haar law,
since the law is the image of the compact unitary group. -/
theorem integrable_pureHaar_continuous {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (Fin d → ℂ) → E} (hf : Continuous f) : Integrable f (pureHaar H) := by
  letI : IsProbabilityMeasure H.law := H.probability
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
    fun i => U.val i ⟨0,hd⟩) := by
    exact continuous_pi (fun i => (continuous_apply (⟨0,hd⟩ : Fin d)).comp
      ((continuous_apply i).comp continuous_subtype_val))
  rw [pureHaar,dif_pos hd]
  apply (integrable_map_measure (μ := H.law) hf.aestronglyMeasurable hc.measurable.aemeasurable).mpr
  exact (hf.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) {g : (Fin d → ℂ) → ℝ} (hg : Continuous g) :
    Integrable g (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  unfold uniformLaw
  simp_rw [Matrix.trace_mul_comm (Matrix.vecMulVec u.ofLp (star u.ofLp))]
  have hc := Complex.continuous_re.comp (HKOT23.GKKT.continuous_outer_trace
    (Matrix.vecMulVec u.ofLp (star u.ofLp)))
  have hm : Measurable (fun v : Fin d → ℂ => ENNReal.ofReal
      ((d:ℝ)*(Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))).re)) :=
    (hc.measurable.const_mul (d:ℝ)).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have he : (fun v => (ENNReal.ofReal ((d:ℝ)*
      (Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))).re)).toReal • g v) =
      (fun v => (d:ℝ)*(Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))).re*g v) := by
    funext v
    have hn : 0 ≤ (Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))).re :=
      HKOT23.GKKT.pure_trace_pairing_nonneg (WithLp.toLp 2 v) _ (Matrix.posSemidef_vecMulVec_self_star _)
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) hn)]
    rfl
  rw [he]
  exact HKOT23.GKKT.integrable_pureHaar_continuous hd H ((continuous_const.mul hc).mul hg)
