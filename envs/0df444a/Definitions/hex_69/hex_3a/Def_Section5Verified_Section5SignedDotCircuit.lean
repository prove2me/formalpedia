-- Prove2me | Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
-- name    : Section5Verified_Section5SignedDotCircuit
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T19:39:51.760794+00:00
-- url     : https://prove2.me/theorems/693a7140-72e1-5815-8ea2-61479db0c71c
-- title:
--   Section5SignedDotCircuit — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5SignedDotCircuit; mechanically extracted with exact Lean declaration spans.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_ec.hex_24.Def_Section5Verified_Section5BilinearAccumulator
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router

/-! Signed binary dot products are compiled by reducing each signed coefficient modulo
the accumulator modulus. Negative coefficients require no additional circuit gates. -/

def section5_residue_coefficient (w : ℕ) (v : ℤ) : ℕ := (v%(2^w:ℕ)).toNat



def section5_integer_bit_value {a : ℕ} (c : Fin a → ℤ) (z : Qubits a) : ℤ :=
  ∑ i, if z i then c i else 0



noncomputable def section5_signed_dot_terms {m n a b : ℕ} (w : ℕ)
    (c : Fin a → ℤ) (d : Fin b → ℤ)
    (u : Fin n → Fin a → Fin m) (x : Fin n → Fin b → Fin m) :
    List (Section5BilinearTerm m) :=
  (Finset.univ : Finset (Fin n × Fin a × Fin b)).toList.map
    (fun j => ⟨u j.1 j.2.1,x j.1 j.2.2,section5_residue_coefficient w (c j.2.1*d j.2.2)⟩)







end


