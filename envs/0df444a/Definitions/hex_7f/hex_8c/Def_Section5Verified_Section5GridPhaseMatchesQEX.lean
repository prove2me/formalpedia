-- Prove2me | Definitions.hex_7f.hex_8c.Def_Section5Verified_Section5GridPhaseMatchesQEX
-- name    : Section5Verified_Section5GridPhaseMatchesQEX
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T19:21:20.194523+00:00
-- url     : https://prove2.me/theorems/7f8ca992-6c5a-4409-9765-00933d1cfb7f
-- title:
--   Section5GridPhaseMatchesQEX — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5GridPhaseMatchesQEX; mechanically extracted with exact Lean declaration spans.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Mathlib
namespace «Aux_w_53_hermite»
end «Aux_w_53_hermite»
section
set_option autoImplicit false

open MeasureTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership Aux_w_53_hermite

/-! The sampled phase vector is exactly the phase branch of the public QEX state. -/



noncomputable def section5_register_equiv (n q : ℕ) : (Fin n → Qubits q) ≃ Qubits (n*q) where
  toFun := flatReg n q
  invFun := splitReg n q
  left_inv z := by
    funext i j
    exact congrArg (fun p : Fin n × Fin q => z p.1 p.2) (finProdFinEquiv.symm_apply_apply (i,j))
  right_inv z := by
    funext k
    exact congrArg z (finProdFinEquiv.apply_symm_apply k)

















end


