-- Prove2me | Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
-- name    : HKOT23Verified_HKOT23SparseMomentFeatures
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:43:01.690156+00:00
-- url     : https://prove2.me/theorems/e908ff63-8505-5f8f-896e-c0d194e75057
-- statement:
--   Given a local matrix $A$, a restriction map from global basis indices to local indices, and a predicate expressing agreement on untouched coordinates, define the global entry to be the corresponding entry of $A$ when the predicate holds and zero otherwise. This is the actual matrix of a local operation tensored with identity, expressed without constructing a dense auxiliary matrix.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23SparseMomentFeatures.lean. https://arxiv.org/pdf/1208.0692v4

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

namespace HKOT23.BHH

/-- Entrywise form of applying a local matrix and the identity on the rest
of a register. The predicate records agreement of untouched wires. -/
noncomputable def sparseEntryEmbedding {d D : ℕ} (allowed : Fin D → Fin D → Prop)
    (restrict : Fin D → Fin d) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  open Classical in Matrix.of fun x y => if allowed x y then A (restrict x) (restrict y) else 0



















end HKOT23.BHH

end


