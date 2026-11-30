-- Prove2me | solution 1 for section5_raw_tomography_joint_success
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T21:10:08.74991+00:00
-- url     : https://prove2.me/submissions/7534f5a8-90c3-4c32-983f-821152b1473e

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
import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Mathlib
import Theorems.hex_9e.hex_14.Thm_section5_finite_conditioned_success
import Theorems.hex_e7.hex_e8.Thm_section5_raw_orientation_success
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! Three finite-QEX votes amplify orientation success, for either sign. -/



theorem section5_qex_distribution_nonneg (n q : ℕ) (z : Qubits (n*q)) :
    0 ≤ section5_qex_distribution n q z := by
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun x _ => (Real.exp_pos _).le))









end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! The actual majority decision outputs a direction close to w, rather than merely
bounding an abstract error predicate. -/













theorem section5_three_qex_weight_nonneg (n q : ℕ)
    (z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q)) : 0 ≤ section5_three_qex_weight n q z := by
  exact mul_nonneg (mul_nonneg (section5_qex_distribution_nonneg n q z.1)
    (section5_qex_distribution_nonneg n q z.2.1)) (section5_qex_distribution_nonneg n q z.2.2)







end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example
open Classical in
theorem solution {T : Type*} [Fintype T]
    (n q : ℕ) (hn : 1 ≤ n) (hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (r : T → EuclideanSpace ℝ (Fin n)) (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hgood : (∑ t,if r t ≠ 0 ∧ ∃ flip : Bool,
        ‖(if flip then -NormedSpace.normalize (r t) else NormedSpace.normalize (r t))-w‖ ≤ ε/6
      then p t else 0) ≥ 11/12) :
    (∑ t,∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
      if section5_oriented_direction w (r t) z ≠ 0 ∧
          ‖NormedSpace.normalize (section5_oriented_direction w (r t) z)-w‖ ≤ ε then
        p t*section5_three_qex_weight n q z else 0) ≥ 73/96 := by
  let G := fun t => r t ≠ 0 ∧ ∃ flip : Bool,
    ‖(if flip then -NormedSpace.normalize (r t) else NormedSpace.normalize (r t))-w‖ ≤ ε/6
  let A := fun t (z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q)) =>
    section5_oriented_direction w (r t) z ≠ 0 ∧
      ‖NormedSpace.normalize (section5_oriented_direction w (r t) z)-w‖ ≤ ε
  letI : DecidablePred G := fun t => inferInstanceAs (Decidable (r t ≠ 0 ∧ ∃ flip : Bool,
    ‖(if flip then -NormedSpace.normalize (r t) else NormedSpace.normalize (r t))-w‖ ≤ ε/6))
  letI : ∀ t, DecidablePred (A t) := fun t z => inferInstanceAs (Decidable
    (section5_oriented_direction w (r t) z ≠ 0 ∧
      ‖NormedSpace.normalize (section5_oriented_direction w (r t) z)-w‖ ≤ ε))
  have hh := section5_finite_conditioned_success p (section5_three_qex_weight n q) hp
    (section5_three_qex_weight_nonneg n q) G A (27/32) (11/12) (by norm_num) hgood
    (fun t ht => by
      obtain ⟨hr,flip,hclose⟩ := ht
      exact section5_raw_orientation_success n q hn hgrid w (r t) hw hr ε hε hε' flip hclose)
  exact (show (73/96:ℝ) ≤ (27/32)*(11/12) by norm_num).trans hh
