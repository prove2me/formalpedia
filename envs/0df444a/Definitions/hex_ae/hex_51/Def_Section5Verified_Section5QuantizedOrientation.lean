-- Prove2me | Definitions.hex_ae.hex_51.Def_Section5Verified_Section5QuantizedOrientation
-- name    : Section5Verified_Section5QuantizedOrientation
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-26T19:46:37.929475+00:00
-- url     : https://prove2.me/theorems/ae51eecd-b473-44a7-bc88-8c2a307bd924
-- title:
--   Section5QuantizedOrientation — verified interface
-- statement:
--   Finite register types, encodings, and structural interfaces used by the Section 5 supporting constructions. The included identities are required to make these definitions importable with their verified semantics.
-- source:
--   Supporting formalization for https://arxiv.org/html/2609.40331v3, Section 5; original source Solutions.Section5QuantizedOrientation; mechanically extracted with exact Lean declaration spans.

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
import Definitions.hex_84.hex_c8.Def_Section5Verified_Section5BoundedWindow
import Definitions.hex_a4.hex_6f.Def_Section5Verified_Section5RealWindow
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! Actual finite-QEX orientation probabilities after the precision-independent
coordinate truncation. The three-vote error remains at most 5/32. -/

noncomputable def section5_bounded_window_vector {n : ℕ} (q : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let B := section5_window_precision n
  section5_real_window_vec ((2:ℤ)^(q/2-B)) ((2:ℤ)^(2*B+1)) (gridSpacing (2^q)) x

def section5_quantized_orientation_error {n q : ℕ} (w u : EuclideanSpace ℝ (Fin n))
    (flip : Bool) (z : Qubits (n*q)) : Prop :=
  if flip then ltf w 0 (gridPoint z)=ltf u 0 (section5_bounded_window_vector q (gridPoint z))
  else ltf w 0 (gridPoint z)≠ltf u 0 (section5_bounded_window_vector q (gridPoint z))









end


