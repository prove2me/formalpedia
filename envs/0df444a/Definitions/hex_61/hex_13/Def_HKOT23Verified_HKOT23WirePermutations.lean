-- Prove2me | Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
-- name    : HKOT23Verified_HKOT23WirePermutations
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:40:45.653303+00:00
-- url     : https://prove2.me/theorems/6113be45-e6d4-55dc-b8f3-a45193b87fe2
-- statement:
--   For a permutation $\sigma$ of the $b$ physical wires, define the permutation of computational-basis bit strings by $$x\longmapsto x\circ\sigma^{-1}.$$ The arrow-congruence definition records this covariant convention exactly. It is used to route two-qubit gates and compare arbitrary placements with adjacent placements without adding qubits.
-- source:
--   Barenco et al., Elementary gates for quantum computation, exact universality and Lemma 7.5: https://arxiv.org/pdf/quant-ph/9503016. Source-aligned local formalization supporting HKOT23 Appendix C.

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH





/-- Reindex the physical wires, with the usual covariant action on
computational basis states. -/
def wirePermutation {b : ℕ} (σ : Equiv.Perm (Fin b)) : Equiv.Perm (Qubits b) :=
  Equiv.arrowCongr σ (Equiv.refl Bool)





end HKOT23.BHH

end


