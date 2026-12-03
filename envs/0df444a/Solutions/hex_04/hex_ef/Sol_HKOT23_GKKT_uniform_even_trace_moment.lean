-- Prove2me | solution 1 for HKOT23.GKKT.uniform_even_trace_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:23:39.326006+00:00
-- url     : https://prove2.me/submissions/fb8c561b-d399-4ec8-9cf1-f7463b3ac77b

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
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
import Theorems.hex_07.hex_a9.Thm_HKOT23_GKKT_concentration_trace_moment_ae
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_ab.hex_a9.Thm_HKOT23_GKKT_uniform_operator_bernstein_envelope
import Theorems.hex_ca.hex_bc.Thm_HKOT23_GKKT_uniform_prelim_error_bound_ae
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)





/-- In particular all absolute scalar moments in GKKT20 Lemma 4 are integrable. -/
theorem uniform_scalar_abs_power_integrable {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (p : ℕ) :
    Integrable (fun v => |scalarObservation u z (WithLp.toLp 2 v)|^p)
      (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  apply integrable_uniformLaw_continuous hd H u
  unfold scalarObservation
  fun_prop

end HKOT23.GKKT

end
section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis State)



/-- All distributional hypotheses for GKKT20's scalar Bernstein step,
proved for the actual uniform POVM on a pure input, without a concentration
or moment-bound premise. -/
theorem uniform_scalar_bernstein_hypotheses {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
    Integrable (fun v => scalarObservation u z (WithLp.toLp 2 v))
      (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
    (∫ v, scalarObservation u z (WithLp.toLp 2 v)
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))=0 ∧
    ∀ p : ℕ, 2 ≤ p →
      Integrable (fun v => |scalarObservation u z (WithLp.toLp 2 v)|^p)
        (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
      (∫ v, |scalarObservation u z (WithLp.toLp 2 v)|^p
        ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ≤
        27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  refine ⟨uniform_pure_probability hd H u hu,?_,
    uniform_scalar_mean_zero hd H u z hu hz,?_⟩
  · apply integrable_uniformLaw_continuous hd H u
    unfold scalarObservation
    fun_prop
  · intro p hp
    exact ⟨uniform_scalar_abs_power_integrable hd H u z p,
      uniform_scalar_moments hd H u z hu hz p hp⟩

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim)

theorem prelim_isHermitian {d n : ℕ} (x : Fin n → (Fin d → ℂ)) :
    (prelim x).IsHermitian := by
  unfold prelim
  apply Matrix.IsHermitian.smul
  · change Matrix.conjTranspose (∑ i, shadow (x i))=∑ i, shadow (x i)
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact ((Matrix.posSemidef_vecMulVec_self_star (x i)).isHermitian.smul
      (IsSelfAdjoint.all ((d:ℝ)+1))).sub Matrix.isHermitian_one
  · exact IsSelfAdjoint.all _





end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw HaarBasis)



theorem shadow_continuous (d : ℕ) : Continuous (shadow (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [shadow,outer,Matrix.sub_apply,Matrix.smul_apply]
  fun_prop

theorem prelim_error_continuous {d n : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (fun x : Fin n → (Fin d → ℂ) =>
      prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)) := by
  unfold prelim
  apply Continuous.sub _ continuous_const
  exact (continuous_finsetSum _ (fun i _ =>
    (shadow_continuous d).comp (continuous_apply i))).const_smul (1/(n:ℝ))



end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw HaarBasis)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : 0 < m) (hN : d+1 ≤ N) (hp : p ≤ N)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) :
    0 ≤ (∫ x, (Matrix.trace ((prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
      ∂Measure.pi (fun _ : Fin m => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))) ∧
    (∫ x, (Matrix.trace ((prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
      ∂Measure.pi (fun _ : Fin m => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))) ≤
        2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p := by
  let μ := Measure.pi (fun _ : Fin m => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))
  letI : IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) :=
    (HKOT23.GKKT.uniform_scalar_bernstein_hypotheses hd H u u hu hu).1
  let A := fun x : Fin m → (Fin d → ℂ) => prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)
  have hA : ∀ x, (A x).IsHermitian := fun x => (HKOT23.GKKT.prelim_isHermitian x).sub
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  have hc : Continuous A := HKOT23.GKKT.prelim_error_continuous u
  have hRm : Measurable (fun x => ‖A x‖) := hc.norm.measurable
  have hTm : Measurable (fun x => (Matrix.trace ((A x)^(2*p))).re) := by
    have hcp : Continuous (fun x => (A x)^(2*p)) := hc.pow (2*p)
    have hct : Continuous (fun x => Matrix.trace ((A x)^(2*p))) := by
      exact continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp hcp))
    exact (Complex.continuous_re.comp hct).measurable
  have htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < ‖A x‖} ≤
      (81:ℝ)^N*Real.exp (-((m:ℝ)/456)*min (r^2) r) := by
    intro r hr
    exact (HKOT23.GKKT.uniform_operator_bernstein_envelope hd H u hu m hm r hr).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 81) hN)
        (Real.exp_pos _).le)
  have ha : 320*(N:ℝ) ≤ (m:ℝ)/456 := by linarith
  have h := HKOT23.GKKT.concentration_trace_moment_ae μ hd A hA hRm ((d:ℝ)+3)
    (HKOT23.GKKT.uniform_prelim_error_bound_ae hd H u hu m hm) N p (by omega) hp hTm ((m:ℝ)/456) ha htail
  have he : 320*(N:ℝ)/((m:ℝ)/456)=145920*(N:ℝ)/(m:ℝ) := by field_simp; ring
  simpa only [he] using h
