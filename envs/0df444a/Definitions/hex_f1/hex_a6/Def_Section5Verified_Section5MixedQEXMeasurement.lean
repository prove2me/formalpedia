-- Prove2me | Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
-- name    : Section5Verified_Section5MixedQEXMeasurement
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T19:40:45.7898+00:00
-- url     : https://prove2.me/theorems/f1a6f3f1-ece2-5c60-af28-de2da28a4116
-- title:
--   Section5MixedQEXMeasurement — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5MixedQEXMeasurement; mechanically extracted with exact Lean declaration spans.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open scoped ComplexConjugate

/-! Three independent QEX states tensored with an arbitrary mixed data register.
Classical post-processing depends only on the diagonal data probabilities; the
proof retains all input coherences and does not assume an intermediate measurement. -/

noncomputable def section5_mixed_qex_density {ι α : Type*} {n q : ℕ}
    (E : ι ≃ α × (Qubits (n*q+1) × Qubits (n*q+1) × Qubits (n*q+1)))
    (σ : Matrix α α ℂ) (w : EuclideanSpace ℝ (Fin n)) : Matrix ι ι ℂ :=
  fun y z => σ (E y).1 (E z).1*section5_three_qex_state (q:=q) w (E y).2*
    conj (section5_three_qex_state (q:=q) w (E z).2)





end


