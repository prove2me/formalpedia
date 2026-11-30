-- Prove2me | solution 1 for section5_majority_decision_correct
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:55:51.07831+00:00
-- url     : https://prove2.me/submissions/ae6f8f38-19a6-41f2-b964-57ad2efa6d97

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
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_ae.hex_51.Def_Section5Verified_Section5QuantizedOrientation
import Mathlib
set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership
theorem solution {n q : ℕ} (w u : EuclideanSpace ℝ (Fin n))
    (flip : Bool) (z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q))
    (h : ¬ section5_quantized_majority_error w u flip z) :
    section5_oriented_direction w u z=(if flip then -u else u) := by
  by_cases ha : ltf w 0 (gridPoint z.1)=ltf u 0 (section5_bounded_window_vector q (gridPoint z.1)) <;>
  by_cases hb : ltf w 0 (gridPoint z.2.1)=ltf u 0 (section5_bounded_window_vector q (gridPoint z.2.1)) <;>
  by_cases hc : ltf w 0 (gridPoint z.2.2)=ltf u 0 (section5_bounded_window_vector q (gridPoint z.2.2)) <;>
  cases flip <;>
    simp [section5_quantized_majority_error,section5_quantized_orientation_error,
      section5_oriented_direction,section5_majority_bit,section5_quantized_vote,ha,hb,hc] at h ⊢
