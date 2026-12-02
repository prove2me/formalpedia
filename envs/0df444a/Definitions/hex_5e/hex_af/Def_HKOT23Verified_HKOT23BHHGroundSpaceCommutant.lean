-- Prove2me | Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
-- name    : HKOT23Verified_HKOT23BHHGroundSpaceCommutant
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:33.589645+00:00
-- url     : https://prove2.me/theorems/5eaf5833-17a9-5297-9f51-5dc0a59ffd69
-- statement:
--   For $d,k\in\mathbb N$, put $r=k+1$ and let $\mathcal M_{d,k}$ be the paired moment index set, equivalent to a pair of length-$r$ words over $\operatorname{Fin}(d)$. Define the complex subspace
--   $$\mathcal P_{d,k}=\operatorname{span}_{\mathbb C}\{\operatorname{vec}_{\mathcal M}(P_\pi):\pi\in S_{k+1}\}\subseteq\mathbb C^{\mathcal M_{d,k}},$$
--   where $\operatorname{vec}_{\mathcal M}$ uses the formalization's explicit moment vectorization and $P_\pi$ is the tensor-permutation matrix.
--
--   This defines the unnormalized permutation span whose identification with the global moment fixed space is established in separate theorems.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHGroundSpaceCommutant.lean, lines 43–46 (source module Solutions.HKOT23BHHGroundSpaceCommutant). BHH16, https://arxiv.org/pdf/1208.0692v4, permutation description of the ground space (58); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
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

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)





noncomputable def permutationMomentSpan (d k : ℕ) :
    Submodule ℂ (HKOT23.MomentIndex d k → ℂ) :=
  Submodule.span ℂ (Set.range (fun π : Equiv.Perm (Fin (k+1)) =>
    (momentVectorization d k (permutationOp d (k+1) π)).ofLp))



end HKOT23.BHH

end


