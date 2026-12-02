-- Prove2me | Definitions.hex_52.hex_37.Def_HKOT23Verified_HKOT23LocalEmbeddingHom
-- name    : HKOT23Verified_HKOT23LocalEmbeddingHom
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:22.932611+00:00
-- url     : https://prove2.me/theorems/5237ca2b-8ac7-559a-9271-15a9a3262a3c
-- statement:
--   For $b\ge2$ qubits and an edge $e\in\operatorname{Fin}(b-1)$, define the multiplicative map
--   $$\iota_e:U(4)\longrightarrow U(2^b)$$
--   by placing a two-qubit unitary on the ordered adjacent wires $(e,e+1)$ and acting identically on all other wires. The bundle also names the two-bit coordinate matrix obtained by reindexing $U\in U(4)$.
--
--   The embedded proofs show that reindexing and placement preserve multiplication and that placement preserves the identity. Thus the group-homomorphism object carries the exact algebraic laws needed for Haar averaging and generated-subgroup arguments.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23LocalEmbeddingHom.lean, lines 10–43 (source module Solutions.HKOT23LocalEmbeddingHom). BHH16, https://arxiv.org/pdf/1208.0692v4, placed local-unitary representation underlying (28)–(29); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
open QAlgorithms QuantumLTF.Membership

namespace HKOT23.BHH

noncomputable def localGateMatrix (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    Matrix (Qubits 2) (Qubits 2) ℂ := U.val.submatrix (bitsEquivFin 2) (bitsEquivFin 2)

theorem localGate_mul (U V : Matrix.unitaryGroup (Fin 4) ℂ) :
    localGateMatrix (U*V)=localGateMatrix U*localGateMatrix V := by
  exact (section5_reindex_hom (bitsEquivFin 2).symm).map_mul' U.val V.val

theorem localEmbeddedUnitary_mul {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (U V : Matrix.unitaryGroup (Fin 4) ℂ) :
    localEmbeddedUnitary hb edge (U*V)=localEmbeddedUnitary hb edge U*localEmbeddedUnitary hb edge V := by
  apply Subtype.ext
  let F := section5_reindex_hom (bitsEquivFin b)
  change F (embedOp (localGateMatrix (U*V)) (adjacentWires hb edge))=
    F (embedOp (localGateMatrix U) (adjacentWires hb edge))*
      F (embedOp (localGateMatrix V) (adjacentWires hb edge))
  rw [localGate_mul,Thm49Primitives.embedOp_mul]
  exact F.map_mul' _ _

theorem localEmbeddedUnitary_one {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) :
    localEmbeddedUnitary hb edge 1=1 := by
  apply Subtype.ext
  have hlocal : localGateMatrix 1=1 := (section5_reindex_hom (bitsEquivFin 2).symm).map_one
  let F := section5_reindex_hom (bitsEquivFin b)
  change F (embedOp (localGateMatrix 1) (adjacentWires hb edge))=1
  rw [hlocal,QAlgorithms.embedOp_one]
  exact F.map_one

/-- Adjacent placement is an actual group representation of the two-qubit
unitary group; it respects products, identities, and hence inverses. -/
noncomputable def localEmbeddingHom {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) :
    Matrix.unitaryGroup (Fin 4) ℂ →* Matrix.unitaryGroup (Fin (2^b)) ℂ where
  toFun := localEmbeddedUnitary hb edge
  map_one' := localEmbeddedUnitary_one hb edge
  map_mul' := localEmbeddedUnitary_mul hb edge

end HKOT23.BHH

end


