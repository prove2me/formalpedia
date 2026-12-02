-- Prove2me | Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
-- name    : HKOT23Verified_HKOT23BarencoRegisterCoordinates
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:51.360135+00:00
-- url     : https://prove2.me/theorems/d13f090f-48ad-5be0-8d74-6578556bef11
-- statement:
--   For an $(n+2)$-qubit basis word, separate wire zero as the target, wire one as the borrowed control, and the remaining $n$ wires as a word $r$. Define
--   $$\mathcal Q_{n+2}\simeq\mathcal Q_n\times(\{0,1\}\sqcup\{0,1\}),$$
--   where the left summand records borrowed control zero and the right summand borrowed control one; the Boolean within either summand is the target value. The auxiliary equivalence $(b,t)\mapsto\operatorname{inl}(t)$ for $b=0$, and $\operatorname{inr}(t)$ for $b=1$, fixes this order.
--
--   For $V\in U(2)$, the bundle also defines the actual controlled-$V$ unitary placed with control wire one and target wire zero, acting identically on the other wires. These objects connect register gates with the block matrices in the exact control recursion.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BarencoRegisterCoordinates.lean, lines 10–66 (source module Solutions.HKOT23BarencoRegisterCoordinates). Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, Lemma 7.5; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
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
open QAlgorithms Thm49Primitives

namespace HKOT23.BHH

def boolSumEquiv : Bool × Bool ≃ Bool ⊕ Bool where
  toFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  invFun x := x.elim (fun t => (false,t)) (fun t => (true,t))
  left_inv x := by rcases x with ⟨b,t⟩; cases b <;> rfl
  right_inv x := by cases x <;> rfl

/-- Separate the target (wire zero), borrowed control (wire one), and
the remaining controls. The sum labels the borrowed control exactly as
in the checked Barenco block identity. -/
def barencoRegisterEquiv (n : ℕ) : Qubits (n+2) ≃ Qubits n × (Bool ⊕ Bool) :=
  ((tailHeadEquiv (n+1)).trans
    (Equiv.prodCongr (tailHeadEquiv n) (Equiv.refl Bool))).trans
    ((Equiv.prodAssoc (Qubits n) Bool Bool).trans
      (Equiv.prodCongr (Equiv.refl (Qubits n)) boolSumEquiv))











noncomputable def borrowedControlUnitary (n : ℕ) (V : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (Qubits (n+2)) ℂ :=
  ⟨embedOp (ctrlGate1App V.val V.property (1:Fin (n+2)) 0 (Fin.zero_ne_one' (n := n+1)).symm).gate.mat
      (ctrlGate1App V.val V.property (1:Fin (n+2)) 0 (Fin.zero_ne_one' (n := n+1)).symm).wires,
    (ctrlGate1App V.val V.property (1:Fin (n+2)) 0 (Fin.zero_ne_one' (n := n+1)).symm).mem.1 |>
      fun h => Thm49Primitives.embedOp_mem_unitaryGroup h _⟩









end HKOT23.BHH

end


