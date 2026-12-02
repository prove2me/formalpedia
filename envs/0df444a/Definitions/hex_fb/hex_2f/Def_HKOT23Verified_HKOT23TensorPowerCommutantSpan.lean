-- Prove2me | Definitions.hex_fb.hex_2f.Def_HKOT23Verified_HKOT23TensorPowerCommutantSpan
-- name    : HKOT23Verified_HKOT23TensorPowerCommutantSpan
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:44.725917+00:00
-- url     : https://prove2.me/theorems/fb2fcc03-d4ce-517e-9969-478dad9f1bc8
-- statement:
--   For $d,r\in\mathbb N$, define the complex linear map from functions on length-$r$ words of ordered basis pairs to matrices on length-$r$ basis words by
--   $$\Phi(f)_{i,j}=f\bigl(a\mapsto(i_a,j_a)\bigr),\qquad i,j:\operatorname{Fin}(r)\to\operatorname{Fin}(d).$$
--   The input has $d^{2r}$ complex coordinates, and the output is a $d^r\times d^r$ matrix with row word $i$ and column word $j$.
--
--   This is the explicit coefficient-to-matrix map used in the proof that a tensor-power commutant lies in the permutation span. The commutant identity is not part of this definition.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23TensorPowerCommutantSpan.lean, lines 10–14 (source module Solutions.HKOT23TensorPowerCommutantSpan). BHH16, https://arxiv.org/pdf/1208.0692v4, Schur–Weyl permutation-span ground-space argument; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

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
open IncoherentPurity.Adaptive (tensorPower permutationOp)

def matrixFromPairedWordFunction (d r : ℕ) :
    ((Fin r → Fin d × Fin d) → ℂ) →ₗ[ℂ] Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ where
  toFun f := fun i j => f (fun k => (i k,j k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl





end HKOT23.BHH

end


