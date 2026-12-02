-- Prove2me | Definitions.hex_23.hex_3b.Def_HKOT23Verified_HKOT23WireConjugation
-- name    : HKOT23Verified_HKOT23WireConjugation
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:13.336233+00:00
-- url     : https://prove2.me/theorems/233b6c02-e697-5fef-8595-c7982bb935c1
-- statement:
--   For $b\in\mathbb N$, bundle the physical-wire action into the group homomorphism
--   $$S_b\longrightarrow\operatorname{Perm}(\mathcal Q_b),\qquad\sigma\longmapsto\bigl(x\mapsto x\circ\sigma^{-1}\bigr),$$
--   where $\mathcal Q_b=\operatorname{Fin}(b)\to\{0,1\}$. The homomorphism object includes the identity and multiplication laws.
--
--   This fixes the covariant wire-permutation convention used when conjugating gate placements and routing adjacent gates.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23WireConjugation.lean, lines 9–12 (source module Solutions.HKOT23WireConjugation). Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, physical-wire routing in exact synthesis; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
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
open QAlgorithms

namespace HKOT23.BHH

def wirePermutationHom (b : ℕ) : Equiv.Perm (Fin b) →* Equiv.Perm (Qubits b) where
  toFun := wirePermutation
  map_one' := by ext x i; rfl
  map_mul' σ τ := by ext x i; rfl



end HKOT23.BHH

end


