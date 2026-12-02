-- Prove2me | Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
-- name    : HKOT23Verified_HKOT23HamiltonianGroundProjection
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:54:04.900159+00:00
-- url     : https://prove2.me/theorems/b17fd1cd-d40a-568a-aed3-d7bd608319aa
-- statement:
--   For a chain of $b\ge2$ qubits and tensor order $k+1$, let $H_{b,k}$ be the actual sum of adjacent complementary Haar moment projections. Define its spectral ground projection by $$G_{b,k}=I-\operatorname{supp}(H_{b,k}).$$ Positivity ensures that this is the projection onto the zero-energy space. Its identification with the global Haar projection is proved separately.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23HamiltonianGroundProjection.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace HKOT23.BHH



/-- The spectral ground projector of the actual local Hamiltonian. -/
noncomputable def localGroundProjection {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :=
  1-spectralSupport (localMomentHamiltonian hb k)
    (localMomentHamiltonian_posSemidef hb k).isHermitian







end HKOT23.BHH

end


