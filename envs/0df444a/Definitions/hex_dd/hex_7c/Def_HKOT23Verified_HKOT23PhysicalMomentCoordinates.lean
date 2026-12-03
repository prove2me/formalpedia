-- Prove2me | Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
-- name    : HKOT23Verified_HKOT23PhysicalMomentCoordinates
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T21:57:58.678264+00:00
-- url     : https://prove2.me/theorems/dd7c444f-cca6-5dd6-b6d1-43b341e6a5ec
-- statement:
--   For local dimension $d$, moment index $k$, chain length $b$, and a specified basis equivalence $e:\operatorname{Fin}(d^b)\simeq(\operatorname{Fin}(b)\to\operatorname{Fin}(d))$, put $r=k+1$ and define the explicit coordinate equivalence
--   $$\mathcal M_{d^b,k}\simeq\left(\operatorname{Fin}(b)\to\bigl((\operatorname{Fin}(r)\to\operatorname{Fin}(d))\times(\operatorname{Fin}(r)\to\operatorname{Fin}(d))\bigr)\right).$$
--   A global moment index is first read as a row word and a column word of length $r$. At physical site $j$, the map records the $j$th coordinate under $e$ of every global row and column basis label, preserving the row-first, column-second order.
--
--   For qubits, define the physical basis equivalence by decoding a label with the circuit library's $(\mathrm{bitsEquivFin}\ b)^{-1}$ and converting each Boolean using $\mathrm{finTwoEquiv}^{-1}$, without permuting the wire indices. The physical moment equivalence specializes the general construction to this exact encoding. These definitions retain either the explicitly supplied basis equivalence or the actual circuit bit order; they assert no mixing or positive-gap estimate and do not prove C.1.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PhysicalMomentCoordinates.lean, lines 11–21 (source module Solutions.HKOT23PhysicalMomentCoordinates). Local coordinate infrastructure refining the chain vectorization shuffle in BHH16 (59), https://arxiv.org/pdf/1208.0692v4, for the circuit register in HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
open QAlgorithms

namespace HKOT23.BHH

/-- Unlike a cardinality-based bijection, this uses the actual physical
wire order of the circuit register. -/
def physicalBasisEquiv (b : ℕ) : Fin (2^b) ≃ (Fin b → Fin 2) :=
  (bitsEquivFin b).symm.trans (Equiv.arrowCongr (Equiv.refl (Fin b)) finTwoEquiv.symm)

def momentChainEquivWith (d k b : ℕ) (e : Fin (d^b) ≃ (Fin b → Fin d)) :
    HKOT23.MomentIndex (d^b) k ≃
      (Fin b → ((Fin (k+1) → Fin d) × (Fin (k+1) → Fin d))) :=
  (momentPairEquiv (d^b) k).trans (chainWordPairEquiv d (k+1) b e).symm

def physicalMomentChainEquiv (k b : ℕ) := momentChainEquivWith 2 k b (physicalBasisEquiv b)











end HKOT23.BHH

end


