-- Prove2me | Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
-- name    : HKOT23Verified_HKOT23PatternControlledGate
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:48.018668+00:00
-- url     : https://prove2.me/theorems/3c411eba-bdd4-55a5-a703-b703f0643d91
-- statement:
--   Let $p\in\mathcal Q_n$ be a Boolean control word and $U\in U(2)$. Define the set of control wires $i+1$ for which $p_i=0$, and let $F_p$ flip precisely those wires while fixing target wire zero. Define
--   $$C_p(U)=F_p\,C_{1^n}(U)\,F_p^{-1}\in U(\mathcal Q_{n+1}),$$
--   where $C_{1^n}(U)$ is the existing all-controls-one unitary. On control words, the associated map leaves coordinate $i$ unchanged if $p_i=1$ and complements it if $p_i=0$.
--
--   This gives the actual conjugation defining a target operation controlled by an arbitrary exact pattern, using the target-first bit convention.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PatternControlledGate.lean, lines 9–54 (source module Solutions.HKOT23PatternControlledGate). Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, controlled-gate constructions and exact synthesis; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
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

def patternFlipSet {n : ℕ} (pat : Qubits n) : Finset (Fin (n+1)) :=
  (Finset.univ.filter fun i => pat i=false).map (Fin.succEmb n)





def patternFlip {n : ℕ} (pat : Qubits n) (r : Qubits n) : Qubits n :=
  fun i => if pat i then r i else !r i







/-- A one-qubit unitary conditioned on an arbitrary exact control word.
The definition is an actual conjugation by one-qubit bit flips. -/
noncomputable def patternControlUnitary {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) : Matrix.unitaryGroup (Qubits (n+1)) ℂ :=
  basisPermutationHom (flipSetEquiv (patternFlipSet pat))*multiControlUnitary n U*
    basisPermutationHom ((flipSetEquiv (patternFlipSet pat))⁻¹)







end HKOT23.BHH

end


