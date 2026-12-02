-- Prove2me | Definitions.hex_07.hex_ea.Def_HKOT23Verified_HKOT23PermutationCommutant
-- name    : HKOT23Verified_HKOT23PermutationCommutant
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:13.533483+00:00
-- url     : https://prove2.me/theorems/07ea4fce-d2cd-5139-989f-e3382e0290e3
-- statement:
--   For $d,r\in\mathbb N$, bundle the existing tensor-permutation matrices into the monoid homomorphism
--   $$S_r\longrightarrow\operatorname{Mat}_{d^r\times d^r}(\mathbb C),\qquad\pi\longmapsto P_\pi.$$
--   Rows and columns are indexed by words $\operatorname{Fin}(r)\to\operatorname{Fin}(d)$, and the permutation acts on a word by $x\mapsto x\circ\pi^{-1}$.
--
--   The object carries the proved identity and product laws. It supplies the representation used in the permutation commutant arguments; the definition does not itself identify any commutant.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PermutationCommutant.lean, lines 10–14 (source module Solutions.HKOT23PermutationCommutant). BHH16, https://arxiv.org/pdf/1208.0692v4, tensor permutations in the Schur–Weyl ground-space description; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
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

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

def tensorPermutationHom (d r : ℕ) :
    Equiv.Perm (Fin r) →* Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ where
  toFun := permutationOp d r
  map_one' := permutationOp_one d r
  map_mul' := permutationOp_mul d r









end HKOT23.BHH

end


