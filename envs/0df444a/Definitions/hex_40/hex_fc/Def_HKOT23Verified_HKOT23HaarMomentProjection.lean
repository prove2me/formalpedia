-- Prove2me | Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
-- name    : HKOT23Verified_HKOT23HaarMomentProjection
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-01T22:39:17.136345+00:00
-- url     : https://prove2.me/theorems/40fcb993-1fc9-5f2a-b10b-b1d51c8b3303
-- title:
--   Haar averaging and the paired moment representation
-- statement:
--   Let $T:G\to R$ be an integrable monoid representation of a measurable group in a real normed algebra, and let $\mu$ be a left-invariant measure. The bundle proves $$T(g)\int_G T(x)\,d\mu(x)=\int_G T(x)\,d\mu(x).$$ When $\mu$ is a probability measure and $R$ is complete, it also proves that the average is idempotent. Finally it defines the actual paired unitary moment representation on the Euclidean moment space, using the proved composition and identity laws. These are exact Haar invariance identities; they assert no quantitative convergence rate.
-- source:
--   Source-aligned supporting formalization for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and BHH16 Eq. (3) (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
open MeasureTheory

namespace HKOT23.BHH

/-- Haar averaging fixes a represented group element on the left. This is
the projection identity used in BHH16 (3), not a spectral-gap assumption. -/
theorem haar_representation_left_fixed {G R : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    [NormedRing R] [NormedAlgebra ℝ R]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (T : G →* R) (hT : Integrable T μ) (g : G) :
    T g*(∫ x, T x ∂μ)=(∫ x, T x ∂μ) := by
  rw [← integral_const_mul_of_integrable hT]
  simp_rw [← map_mul]
  exact integral_mul_left_eq_self T g



/-- The average of an integrable representation under probability Haar is
idempotent; no quantitative mixing claim is part of this identity. -/
theorem haar_representation_idempotent {G R : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (T : G →* R) (hT : Integrable T μ) :
    (∫ x, T x ∂μ)*(∫ x, T x ∂μ)=(∫ x, T x ∂μ) := by
  rw [← integral_mul_const_of_integrable hT]
  simp_rw [haar_representation_left_fixed μ T hT]
  simp

/-- The previously defined paired moment operators form an actual
representation of U(d), so the Haar identities apply without additional
algebraic hypotheses. -/
noncomputable def unitaryMomentHom (d k : ℕ) :
    Matrix.unitaryGroup (Fin d) ℂ →*
      (EuclideanSpace ℂ (HKOT23.MomentIndex d k) →L[ℂ]
        EuclideanSpace ℂ (HKOT23.MomentIndex d k)) where
  toFun := HKOT23.unitaryMomentMap d k
  map_one' := HKOT23.unitaryMomentMap_one d k
  map_mul' := HKOT23.unitaryMomentMap_mul d k

end HKOT23.BHH

end


