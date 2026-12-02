-- Prove2me | Definitions.hex_22.hex_cd.Def_HKOT23Verified_Section5MeasuredChannel
-- name    : HKOT23Verified_Section5MeasuredChannel
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:24.209985+00:00
-- url     : https://prove2.me/theorems/22cd7cc3-ae82-5b46-a446-b0914a151c85
-- statement:
--   For an ordered wire injection $o:\operatorname{Fin}(s)\hookrightarrow\operatorname{Fin}(m)$, define the explicit basis equivalence
--   $$\mathcal Q_m\simeq\mathcal Q_s\times\bigl(\{j\in\operatorname{Fin}(m):j\notin\operatorname{range}(o)\}\to\{0,1\}\bigr).$$
--   It sends a register word $z$ to its selected coordinates $z\circ o$ and its restriction to the complementary wires; the inverse assembles those values on their respective wires.
--
--   The bundle includes the proved equivalence between agreement on all complementary wires and equality of the second coordinates. These are the subsystem coordinates used by measured-channel and gate-embedding arguments; no new measured channel is defined here.
-- source:
--   Source-aligned local formalization: Solutions/Section5MeasuredChannel.lean, lines 58–92 (source module Solutions.Section5MeasuredChannel). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2, selected-register and measured-channel support; Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, subsystem coordinates.

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership.Supplement
open scoped ComplexOrder ComplexConjugate MatrixOrder













noncomputable def section5_out_equiv {m o : ℕ} (out : Fin o ↪ Fin m) :
    Qubits m ≃ Qubits o × ({j : Fin m // ¬ ∃ i : Fin o, out i = j} → Bool) where
  toFun z := (z ∘ out, fun j => z j)
  invFun p j := if h : ∃ i : Fin o, out i = j then p.1 h.choose else p.2 ⟨j,h⟩
  left_inv z := by
    funext j
    change (if h : ∃ i : Fin o, out i = j then z (out h.choose) else z j) = z j
    split_ifs with h
    · change z (out h.choose) = z j
      rw [h.choose_spec]
    · rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      have hi : ∃ i' : Fin o, out i' = out i := ⟨i,rfl⟩
      change (if h : ∃ i' : Fin o, out i' = out i then p.1 h.choose else _) = p.1 i
      rw [dif_pos hi, out.injective hi.choose_spec]
    · funext j
      change (if h : ∃ i : Fin o, out i = j.val then p.1 h.choose else _) = p.2 j
      rw [dif_neg j.property]



theorem section5_out_equiv_rest {m o : ℕ} (out : Fin o ↪ Fin m) (z z' : Qubits m) :
    (∀ j : Fin m, (∀ i : Fin o, out i ≠ j) → z j = z' j) ↔
      (section5_out_equiv out z).2 = (section5_out_equiv out z').2 := by
  constructor
  · intro h
    funext j
    exact h j.val (fun i hi => j.property ⟨i,hi⟩)
  · intro h j hj
    exact congrFun h ⟨j, by rintro ⟨i,hi⟩; exact hj i hi⟩



















end


