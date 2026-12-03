-- Prove2me | Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
-- name    : HKOT23Verified_HKOT23SparseMomentIndices
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:57:59.556924+00:00
-- url     : https://prove2.me/theorems/a6dc13a9-b47b-5068-9ba7-da6cc2e17e9e
-- statement:
--   For a map from global basis indices to local indices, define its componentwise action on the paired tensor-moment index of order k+1. Define the left and right words by adjoining the distinguished coordinate to the k remaining coordinates. Given a predicate describing agreement outside a local register, the moment-support predicate requires that agreement for both words at every tensor position. These definitions are supplied as a continuation of the sparse-entry embedding bundle, preserving the earlier published declarations.
-- source:
--   Solutions/HKOT23SparseMomentFeatures.lean, restrictMomentIndex through sparseMomentAllowed; HKOT23 Appendix C and BHH16 moment coordinates.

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



def restrictMomentIndex {d D k : ℕ} (restrict : Fin D → Fin d)
    (x : HKOT23.MomentIndex D k) : HKOT23.MomentIndex d k :=
  ((restrict x.1.1,restrict x.1.2),
    ((fun q => restrict (x.2.1 q)),(fun q => restrict (x.2.2 q))))

def momentLeftIndices {D k : ℕ} (x : HKOT23.MomentIndex D k) : Fin (k+1) → Fin D :=
  Fin.cons x.1.1 x.2.1

def momentRightIndices {D k : ℕ} (x : HKOT23.MomentIndex D k) : Fin (k+1) → Fin D :=
  Fin.cons x.1.2 x.2.2

def sparseMomentAllowed {D k : ℕ} (allowed : Fin D → Fin D → Prop)
    (x y : HKOT23.MomentIndex D k) : Prop :=
  ∀ q : Fin (k+1), allowed (momentLeftIndices x q) (momentLeftIndices y q) ∧
    allowed (momentRightIndices x q) (momentRightIndices y q)











end HKOT23.BHH

end


