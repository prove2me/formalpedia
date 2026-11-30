-- Prove2me | solution 1 for Section5DecoderLayout.record_matrix_read
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:52:01.104538+00:00
-- url     : https://prove2.me/submissions/1958e36d-124d-4285-a3fc-58502b9a01a3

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
import Definitions.hex_3c.hex_cb.Def_Section5Verified_Section5ComplexMatrixCircuit
import Definitions.hex_9c.hex_cc.Def_Section5Verified_Section5DecoderLayout
import Definitions.hex_7e.hex_0b.Def_Section5Verified_Section5ExactMatrixPowerCircuit
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_02.hex_af.Def_Section5Verified_Section5ScoredColumnMatrix
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
open QuantumLTF.Membership.Supplement.LcgSym54

namespace Section5DecoderLayout



































@[simp] theorem part_on {N K b f : ℕ} (imaginary : Bool) (j i : Fin (N+1)) (e : Fin (b+1)) :
    part (K:=K) (f:=f) imaginary j (finProdFinEquiv (i,e))=
      matrix (f:=f) (Fin.last K) ((section5_complex_entry_index (N+1)).symm (imaginary,i,j)) e := by
  change code N K b f (Wire.matrix (Fin.last K)
    ((section5_complex_entry_index (N+1)).symm
      (imaginary,(finProdFinEquiv.symm (finProdFinEquiv (i,e))).1,j))
    (finProdFinEquiv.symm (finProdFinEquiv (i,e))).2)=_
  rw [Equiv.symm_apply_apply]
  rfl













end Section5DecoderLayout

end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
open QuantumLTF.Membership.Supplement.LcgSym54

namespace Section5DecoderLayout



@[simp] theorem records_real {N K b f : ℕ} (j : Fin (N+1)) (i : Fin (payloadWidth N b)) :
    records (K:=K) (b:=b) (f:=f) j (realField N b i)=part false j i := by
  change records j (Fin.natAdd _ (Fin.castAdd _ i))=_
  unfold records
  rw [combineEmb_natAdd,combineEmb_castAdd]

@[simp] theorem records_imag {N K b f : ℕ} (j : Fin (N+1)) (i : Fin (payloadWidth N b)) :
    records (K:=K) (b:=b) (f:=f) j (imagField N b i)=part true j i := by
  change records j (Fin.natAdd _ (Fin.natAdd _ i))=_
  unfold records
  rw [combineEmb_natAdd,combineEmb_natAdd]













end Section5DecoderLayout

end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives

/-! Final signed decoding of the fixed-width matrix-power circuit. The register
width is linear in the number of products and the input/dimension bit bounds. -/

@[ext] theorem Section5IntegerMatrix.ext {n : ℕ} {A B : Section5IntegerMatrix n}
    (hre : A.re=B.re) (him : A.im=B.im) : A=B := by
  cases A
  cases B
  cases hre
  cases him
  rfl









end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives Thm410Router
open QuantumLTF.Membership.Supplement.LcgSym54
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout
theorem solution {N K b f : ℕ} (z : Qubits (Section5DecoderLayout.width N K b f)) :
    section5_record_integer_matrix Section5DecoderLayout.records (Section5DecoderLayout.realField N b) (Section5DecoderLayout.imagField N b) z=
      section5_signed_matrix_read (Section5DecoderLayout.matrix (f:=f) (Fin.last K)) z := by
  apply Section5IntegerMatrix.ext <;> funext i j
  · change section5_integer_bit_value (section5_twos_coefficient (b+1))
      (fun e => z (Section5DecoderLayout.records j (Section5DecoderLayout.realField N b (finProdFinEquiv (i,e)))))=_
    simp only [Section5DecoderLayout.records_real,Section5DecoderLayout.part_on,section5_signed_matrix_read,Function.comp_def]
  · change section5_integer_bit_value (section5_twos_coefficient (b+1))
      (fun e => z (Section5DecoderLayout.records j (Section5DecoderLayout.imagField N b (finProdFinEquiv (i,e)))))=_
    simp only [Section5DecoderLayout.records_imag,Section5DecoderLayout.part_on,section5_signed_matrix_read,Function.comp_def]
