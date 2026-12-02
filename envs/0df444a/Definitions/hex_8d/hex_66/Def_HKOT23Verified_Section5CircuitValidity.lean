-- Prove2me | Definitions.hex_8d.hex_66.Def_HKOT23Verified_Section5CircuitValidity
-- name    : HKOT23Verified_Section5CircuitValidity
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:49.063196+00:00
-- url     : https://prove2.me/theorems/8d6692fb-f397-5188-bf64-a5b5a8fae116
-- statement:
--   Let $M$ be a unitary matrix on $k$ qubits and let $w:\operatorname{Fin}(k)\hookrightarrow\operatorname{Fin}(n)$ select ordered wires of an $n$-qubit register. The existing embedded operator is unitary:
--   $$\operatorname{embedOp}(M,w)\in U(\mathcal Q_n).$$
--   It acts as $M$ on the selected subsystem and as the identity on the complementary wires, as seen through the explicit selected/complement coordinate equivalence.
--
--   This bundle contains the proved embedding-validity theorem needed by register gate constructions. It defines no new circuit or channel.
-- source:
--   Source-aligned local formalization: Solutions/Section5CircuitValidity.lean, lines 11–30 (source module Solutions.Section5CircuitValidity). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2, circuit realization support; Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, subsystem embedding of unitary gates.

import Definitions.hex_22.hex_cd.Def_HKOT23Verified_Section5MeasuredChannel
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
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
open QAlgorithms QuantumLTF.Membership
open scoped Kronecker

theorem section5_embed_unitary {k n : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ)
    (wires : Fin k ↪ Fin n) : embedOp M wires ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  classical
  let Env := {j : Fin n // ¬ ∃ i : Fin k, wires i = j} → Bool
  let E := section5_out_equiv wires
  let H := M ⊗ₖ (1 : Matrix Env Env ℂ)
  have heq : embedOp M wires = H.submatrix E E := by
    ext y z
    have hr : (∀ j : Fin n, j ∉ Set.range wires → y j = z j) ↔ (E y).2 = (E z).2 := by
      simpa only [Set.mem_range, not_exists] using section5_out_equiv_rest wires y z
    change (if ∀ j : Fin n, j ∉ Set.range wires → y j = z j then M (y ∘ wires) (z ∘ wires) else 0) =
      M (y ∘ wires) (z ∘ wires) * (1 : Matrix Env Env ℂ) (E y).2 (E z).2
    rw [Matrix.one_apply]
    by_cases h : ∀ j : Fin n, j ∉ Set.range wires → y j = z j
    · rw [if_pos h, if_pos (hr.mp h), mul_one]
    · rw [if_neg h, if_neg (fun he => h (hr.mpr he)), mul_zero]
  rw [heq]
  exact Unitary.map_mem (section5_reindex_hom E.symm).toStarAlgHom
    (Matrix.kronecker_mem_unitary hM (one_mem _))













end


