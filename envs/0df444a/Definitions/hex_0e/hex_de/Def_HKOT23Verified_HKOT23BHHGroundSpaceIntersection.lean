-- Prove2me | Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
-- name    : HKOT23Verified_HKOT23BHHGroundSpaceIntersection
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:00.422918+00:00
-- url     : https://prove2.me/theorems/0ede042f-e2e8-5ae9-a431-7d82c1f893dd
-- statement:
--   For a finite complex square matrix P, assume that P is Hermitian and idempotent. Then I-P is positive semidefinite. The supplied proof identifies I-P with (I-P)* (I-P), where the star denotes conjugate transpose. This elementary positivity result is embedded in the definition dependency graph because restricted Hamiltonian constructions use it. It asserts no positive spectral-gap bound.
-- source:
--   Solutions/HKOT23BHHGroundSpaceIntersection.lean, orthogonal_complement_posSemidef; BHH16 complementary Haar projectors, https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open Matrix



theorem orthogonal_complement_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : P.IsHermitian) (hPP : P*P=P) :
    (1-P).PosSemidef := by
  have hS : (1-P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hidem : (1-P)*(1-P)=1-P := by
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hPP]; abel
  have he : (1-P).conjTranspose*(1-P)=1-P := by rw [hS.eq,hidem]
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rwa [he] at hpos





end HKOT23.BHH

end


