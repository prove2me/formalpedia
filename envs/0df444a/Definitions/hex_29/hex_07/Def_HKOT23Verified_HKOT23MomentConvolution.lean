-- Prove2me | Definitions.hex_29.hex_07.Def_HKOT23Verified_HKOT23MomentConvolution
-- name    : HKOT23Verified_HKOT23MomentConvolution
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-01T22:47:44.495153+00:00
-- url     : https://prove2.me/theorems/29074b24-d810-5a5a-84b8-2e8a507bd1f4
-- title:
--   Independent-increment unitary walk law
-- statement:
--   Given a measure $\mu$ on the complex unitary group $U(d)$, define the length-$n$ walk measure recursively by $$\mu_0=\delta_I,\qquad \mu_{n+1}=\mu*\mu_n.$$ Here $*$ is multiplicative measure convolution and $\delta_I$ is the Dirac measure at the identity unitary. When $\mu$ is a probability measure, this is the distribution of the product of $n$ independent increments with common law $\mu$. The definition is provided for arbitrary measures and asserts no convergence or spectral gap.
-- source:
--   BHH16 Eq. (3), convolution powers of unitary ensembles: https://arxiv.org/pdf/1208.0692v4. Source-aligned support for HKOT23 Appendix C: https://arxiv.org/pdf/2302.14066v2.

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
set_option maxHeartbeats 200000
open MeasureTheory

namespace HKOT23







/-- Distribution of a length-n walk with independent unitary increments. -/
noncomputable def momentWalkLaw {d : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) : ℕ →
      Measure (Matrix.unitaryGroup (Fin d) ℂ)
  | 0 => Measure.dirac 1
  | n+1 => μ.mconv (momentWalkLaw μ n)







end HKOT23

end


