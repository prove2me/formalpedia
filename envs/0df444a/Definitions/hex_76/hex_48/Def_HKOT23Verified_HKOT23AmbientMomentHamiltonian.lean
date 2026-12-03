-- Prove2me | Definitions.hex_76.hex_48.Def_HKOT23Verified_HKOT23AmbientMomentHamiltonian
-- name    : HKOT23Verified_HKOT23AmbientMomentHamiltonian
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:48.993204+00:00
-- url     : https://prove2.me/theorems/76487c76-54d9-59da-aa9c-aea954e6f4a3
-- statement:
--   Let $b\ge2$ be the number of qubits, let $k\in\mathbb N$, and put $r=k+1$. For each open-chain edge $e\in\operatorname{Fin}(b-1)$, let $P_e$ be the actual Haar moment projector obtained by averaging the paired $r$-copy moment representation of a two-qubit Haar unitary placed on physical wires $(e,e+1)$. For a selected finite set of edges $s$, define
--   $$H_s=\sum_{e\in s}(I-P_e).$$
--   This is the unnormalized interaction sum. It acts on the original full-chain paired moment space $\mathbb C^{\mathcal M_{2^b,k}}$, of dimension $(2^b)^{2(k+1)}$, for every $s$; restricting the selected interactions does not replace the ambient register or its Hilbert space.
--
--   The definition provides the actual restricted Hamiltonian used to connect spectral ground projections with ambient common fixed spaces. It supplies no strictly positive spectral-gap bound and does not prove HKOT23 Lemma C.1.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23AmbientMomentHamiltonian.lean, lines 12–17 (source module Solutions.HKOT23AmbientMomentHamiltonian). Restriction of the actual open-chain Hamiltonian in BHH16 (28)–(29), https://arxiv.org/pdf/1208.0692v4, supporting HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_0e.hex_de.Def_HKOT23Verified_HKOT23BHHGroundSpaceIntersection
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
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH

/-- Restriction of the actual BHH Hamiltonian to selected interactions,
acting on the original full-chain space. No new Hilbert space is chosen. -/
noncomputable def restrictedMomentHamiltonian {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) :
    Matrix (HKOT23.MomentIndex (2^b) k) (HKOT23.MomentIndex (2^b) k) ℂ :=
  ∑ edge : s,(1-placedHaarProjector hb edge.val k)

theorem restrictedMomentHamiltonian_posSemidef {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (s : Finset (Fin (b-1))) : (restrictedMomentHamiltonian hb k s).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro edge _
  exact orthogonal_complement_posSemidef _ (placedHaarProjector_isHermitian hb edge.val k)
    (placedHaarProjector_idempotent hb edge.val k)











end HKOT23.BHH

end


