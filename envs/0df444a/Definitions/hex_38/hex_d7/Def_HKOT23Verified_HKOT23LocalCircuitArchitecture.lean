-- Prove2me | Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
-- name    : HKOT23Verified_HKOT23LocalCircuitArchitecture
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:47.61116+00:00
-- url     : https://prove2.me/theorems/38d72fe0-86c9-5a37-8fac-205ee4055d61
-- statement:
--   For an open chain of $b\ge2$ qubits, define the ordered adjacent-wire embedding for each edge $e\in\operatorname{Fin}(b-1)$ by $i\mapsto e+i$ for $i\in\operatorname{Fin}(2)$. Reindex an arbitrary $U\in U(4)$ into the circuit library's two-bit basis, and form its gate application on these two existing register wires.
--
--   For $n$ chosen edges and $n$ two-qubit unitaries, the bundle defines the circuit list in their supplied order. It includes the proof that each gate lies in the library's $\mathrm{gates12}$ set, meaning arbitrary unitary gates of arity one or two. There are exactly $b-1$ edge choices, and no auxiliary register is added.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23LocalCircuitArchitecture.lean, lines 10–38 (source module Solutions.HKOT23LocalCircuitArchitecture). BHH16, https://arxiv.org/pdf/1208.0692v4, local random-circuit architecture (28)–(29); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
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
open QAlgorithms QuantumLTF.Membership

namespace HKOT23.BHH

/-- Ordered adjacent wires of the open chain used by BHH16. There are b-1
choices, so the step average is normalized by b-1, not by b. -/
def adjacentWires {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) : Fin 2 ↪ Fin b where
  toFun i := ⟨edge.val+i.val,by omega⟩
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega

/-- One arbitrary two-qubit unitary, expressed in the circuit's bit order.
The platform's gates12 denotes arity one or two, not a finite alphabet. -/
noncomputable def localGate (U : Matrix.unitaryGroup (Fin 4) ℂ) : Gate :=
  ⟨2,U.val.submatrix (bitsEquivFin 2) (bitsEquivFin 2)⟩

theorem localGate_mem (U : Matrix.unitaryGroup (Fin 4) ℂ) : localGate U ∈ gates12 := by
  have hU := Unitary.map_mem
    (section5_reindex_hom (bitsEquivFin 2).symm).toStarAlgHom U.property
  exact ⟨hU,by norm_num [localGate],by norm_num [localGate]⟩

/-- A source local-random-circuit step uses exactly two existing register
wires. No auxiliary quantum register is added. -/
noncomputable def localApplication {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1))
    (U : Matrix.unitaryGroup (Fin 4) ℂ) : GateApp gates12 b where
  gate := localGate U
  mem := localGate_mem U
  wires := adjacentWires hb edge

/-- A word of adjacent two-qubit operations, performed in the source order. -/
noncomputable def localWordCircuit {b : ℕ} (hb : 2 ≤ b) (n : ℕ)
    (edges : Fin n → Fin (b-1))
    (gates : Fin n → Matrix.unitaryGroup (Fin 4) ℂ) : Circuit gates12 b :=
  List.ofFn (fun j => localApplication hb (edges j) (gates j))





end HKOT23.BHH

end


