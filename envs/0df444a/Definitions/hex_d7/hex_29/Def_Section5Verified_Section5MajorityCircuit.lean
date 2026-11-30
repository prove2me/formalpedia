-- Prove2me | Definitions.hex_d7.hex_29.Def_Section5Verified_Section5MajorityCircuit
-- name    : Section5Verified_Section5MajorityCircuit
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T19:41:13.761322+00:00
-- url     : https://prove2.me/theorems/d7291f4e-cd03-5bc9-8029-8b004bd3af24
-- title:
--   Section5MajorityCircuit — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5MajorityCircuit; mechanically extracted with exact Lean declaration spans.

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
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership

/-! A majority decision compiled to exactly three reversible Toffoli gates. -/



def section5_majority_circuit {m : ℕ} (v : Fin 3 ↪ Fin m) (t : Fin m)
    (ht : t ∉ Set.range v) : Circuit gatesRev m :=
  [section5_rev_toffoli (section5_boolean_wire3 (v 0) (v 1) t
      (v.injective.ne (by decide)) (fun h => ht ⟨0,h⟩) (fun h => ht ⟨1,h⟩)),
    section5_rev_toffoli (section5_boolean_wire3 (v 0) (v 2) t
      (v.injective.ne (by decide)) (fun h => ht ⟨0,h⟩) (fun h => ht ⟨2,h⟩)),
    section5_rev_toffoli (section5_boolean_wire3 (v 1) (v 2) t
      (v.injective.ne (by decide)) (fun h => ht ⟨1,h⟩) (fun h => ht ⟨2,h⟩))]





end


