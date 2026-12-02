-- Prove2me | Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
-- name    : HKOT23Verified_HKOT23LocalCircuitFeatures
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:36.227629+00:00
-- url     : https://prove2.me/theorems/7a66006c-f610-5eed-b116-bdba8f303bfb
-- statement:
--   For a $b\ge2$ qubit register, an adjacent edge, and a two-qubit unitary $U$, define the actual embedded global unitary in the integer computational basis. Auxiliary definitions restrict a global basis state to the selected pair and express agreement on the other wires. These describe the matrix entries of one physical circuit step.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23LocalCircuitFeatures.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
import Definitions.hex_8d.hex_66.Def_HKOT23Verified_Section5CircuitValidity
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
open MeasureTheory QAlgorithms QuantumLTF.Membership

namespace HKOT23.BHH

def localRestAgreement {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (x y : Fin (2^b)) : Prop :=
  ∀ q : Fin b, q ∉ Set.range (adjacentWires hb edge) →
    (bitsEquivFin b).symm x q=(bitsEquivFin b).symm y q

def localRestriction {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (x : Fin (2^b)) : Fin 4 :=
  bitsEquivFin 2 ((bitsEquivFin b).symm x ∘ adjacentWires hb edge)

/-- The actual unitary of an adjacent two-qubit gate, reindexed by the
standard integer basis of the b-qubit register. -/
noncomputable def localEmbeddedUnitary {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (U : Matrix.unitaryGroup (Fin 4) ℂ) : Matrix.unitaryGroup (Fin (2^b)) ℂ :=
  ⟨(embedOp (localGate U).mat (adjacentWires hb edge)).submatrix
    (bitsEquivFin b).symm (bitsEquivFin b).symm,
    Unitary.map_mem (section5_reindex_hom (bitsEquivFin b)).toStarAlgHom
      (section5_embed_unitary (localGate U).mat (localGate_mem U).1 (adjacentWires hb edge))⟩

theorem localEmbeddedUnitary_val {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (U : Matrix.unitaryGroup (Fin 4) ℂ) :
    (localEmbeddedUnitary hb edge U).val=
      sparseEntryEmbedding (localRestAgreement hb edge) (localRestriction hb edge) U.val := by
  classical
  ext x y
  simp only [localEmbeddedUnitary,embedOp,localGate,Matrix.submatrix_apply,
    sparseEntryEmbedding,Matrix.of_apply,localRestAgreement,localRestriction]



end HKOT23.BHH

end


