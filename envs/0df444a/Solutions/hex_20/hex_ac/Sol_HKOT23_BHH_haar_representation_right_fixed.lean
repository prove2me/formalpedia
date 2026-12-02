-- Prove2me | solution 1 for HKOT23.BHH.haar_representation_right_fixed
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-01T22:39:25.645944+00:00
-- url     : https://prove2.me/submissions/d5d23a97-371d-4a71-b928-d9055b1b21d7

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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {G R : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    [NormedRing R] [NormedAlgebra ℝ R]
    (μ : Measure G) [Measure.IsMulRightInvariant μ]
    (T : G →* R) (hT : Integrable T μ) (g : G) :
    (∫ x, T x ∂μ)*T g=(∫ x, T x ∂μ) := by
  rw [← integral_mul_const_of_integrable hT]
  simp_rw [← map_mul]
  exact integral_mul_right_eq_self T g
