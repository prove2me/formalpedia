-- Prove2me | solution 1 for Section5DecoderLayout.uniform_integer_direction_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:58:32.095738+00:00
-- url     : https://prove2.me/submissions/9f637ff0-b22f-4583-9148-2759b785cbdd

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
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_9c.hex_cc.Def_Section5Verified_Section5DecoderLayout
import Definitions.hex_de.hex_c2.Def_Section5Verified_Section5DyadicDecoderParameters
import Definitions.hex_50.hex_61.Def_Section5Verified_Section5IntegerDirectionCircuit
import Definitions.hex_7d.hex_92.Def_Section5Verified_Section5IntegerDirectionSpec
import Definitions.hex_fa.hex_c6.Def_Section5Verified_Section5ReconstructionPrecision
import Mathlib
import Theorems.hex_51.hex_ee.Thm_Section5DecoderLayout_integer_matrix_direction_spec
import Theorems.hex_6d.hex_31.Thm_Section5DecoderLayout_uniform_decoder_gate_bound
import Theorems.hex_89.hex_de.Thm_section5_decoder_parameters_sufficient
import Theorems.hex_cd.hex_75.Thm_section5_decoder_power_gate_bound
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives InnerProductSpace
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout
theorem solution (N : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    let K := section5_decoder_iterations (N+1) ε
    let f := section5_decoder_fraction_bits (N+1) ε
    let b := section5_decoder_integer_width (N+1) ε
    ∃ circ : Circuit gatesRev (Section5DecoderLayout.width N K b f),
      (circ.size:ℝ) ≤ (10:ℝ)^36*(((N+1:ℕ):ℝ)/ε)^15 ∧
      Section5DecoderLayout.DirectionSpec N K b f f ε circ := by
  obtain ⟨hiter,hbits,hn,hf,hfit,hwidth⟩ := section5_decoder_parameters_sufficient (N+1) ε hε
  obtain ⟨circ,hsize,hact⟩ := Section5DecoderLayout.integer_matrix_direction_spec N
    (section5_decoder_iterations (N+1) ε) (section5_decoder_integer_width (N+1) ε)
    (section5_decoder_fraction_bits (N+1) ε) (section5_decoder_fraction_bits (N+1) ε)
    (section5_binary_precision ((N+1:ℕ):ℝ)) hn hwidth hf hfit ε hε hε' hiter hbits
  refine ⟨circ,?_,?_⟩
  · have hsize' : (circ.size:ℝ) ≤
        ((88*(N+1)^3*(section5_decoder_integer_width (N+1) ε+1)^3)*
          section5_decoder_iterations (N+1) ε:ℕ)+
        (Section5DecoderLayout.decoderGateBound N (section5_decoder_integer_width (N+1) ε)
          (section5_decoder_fraction_bits (N+1) ε):ℝ) := by
      have hh : (circ.size:ℝ) ≤
          (((88*(N+1)^3*(section5_decoder_integer_width (N+1) ε+1)^3)*
            section5_decoder_iterations (N+1) ε+
            Section5DecoderLayout.decoderGateBound N (section5_decoder_integer_width (N+1) ε)
              (section5_decoder_fraction_bits (N+1) ε):ℕ):ℝ) := Nat.cast_le.mpr hsize
      rw [Nat.cast_add] at hh
      exact hh
    have hp := section5_decoder_power_gate_bound (N+1) (by omega) ε hε hε'
    have hd := Section5DecoderLayout.uniform_decoder_gate_bound N ε hε hε'
    let x := ((N+1:ℕ):ℝ)/ε
    have hn1 : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast (show 1 ≤ N+1 by omega)
    have hnle : ((N+1:ℕ):ℝ) ≤ x := by
      apply (le_div_iff₀ hε).mpr
      exact (mul_le_mul_of_nonneg_left hε'.le (by positivity)).trans_eq (mul_one _)
    have hx : 1 ≤ x := hn1.trans hnle
    have hpow : x^13 ≤ x^15 := pow_le_pow_right₀ hx (by omega)
    calc
      _ ≤ (10:ℝ)^25*x^13+(10:ℝ)^35*x^15 := hsize'.trans (add_le_add hp hd)
      _ ≤ (10:ℝ)^25*x^15+(10:ℝ)^35*x^15 :=
        add_le_add (mul_le_mul_of_nonneg_left hpow (by norm_num)) le_rfl
      _ = ((10:ℝ)^25+(10:ℝ)^35)*x^15 := by ring
      _ ≤ (10:ℝ)^36*x^15 := mul_le_mul_of_nonneg_right (by norm_num)
        (pow_nonneg (le_trans (by norm_num) hx) 15)
  · exact hact
