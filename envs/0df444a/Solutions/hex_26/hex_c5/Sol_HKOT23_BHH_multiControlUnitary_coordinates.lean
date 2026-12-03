-- Prove2me | solution 1 for HKOT23.BHH.multiControlUnitary_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:11.143311+00:00
-- url     : https://prove2.me/submissions/d128a9a6-e769-4880-9322-830f31daa202

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives

namespace HKOT23.BHH





theorem barencoRegisterEquiv_symm_inl (n : ℕ) (r : Qubits n) (t : Bool) :
    (barencoRegisterEquiv n).symm (r,Sum.inl t)=Fin.cons t (Fin.cons false r) := rfl

theorem barencoRegisterEquiv_symm_inr (n : ℕ) (r : Qubits n) (t : Bool) :
    (barencoRegisterEquiv n).symm (r,Sum.inr t)=Fin.cons t (Fin.cons true r) := rfl

















end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH













theorem controlsTrue_cons {n : ℕ} (b : Bool) (x : Qubits n) :
    controlsTrue (Fin.cons b x)=(b && controlsTrue x) := by
  classical
  cases b <;> simp [controlsTrue,Fin.forall_fin_succ]



theorem multiControlUnitary_entry (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ)
    (x y : Qubits (n+1)) :
    (multiControlUnitary n U).val x y=
      if Fin.tail x=Fin.tail y then
        (if controlsTrue (Fin.tail x) then U.val (x 0) (y 0) else (1:Matrix Bool Bool ℂ) (x 0) (y 0))
      else 0 := by
  classical
  simp only [multiControlUnitary,Matrix.submatrix_apply,blockDiagonalMatrix,tailHeadEquiv,Equiv.coe_fn_mk]
  split_ifs <;> rfl

end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ) :
    (HKOT23.BHH.multiControlUnitary (n+1) U).val.submatrix (HKOT23.BHH.barencoRegisterEquiv n).symm
      (HKOT23.BHH.barencoRegisterEquiv n).symm=
      HKOT23.BHH.blockDiagonalMatrix (fun r : Qubits n =>
        Matrix.fromBlocks (1:Matrix Bool Bool ℂ) 0 0 (if HKOT23.BHH.controlsTrue r then U.val else 1)) := by
  classical
  ext ⟨r,s⟩ ⟨r',s'⟩
  simp only [Matrix.submatrix_apply,HKOT23.BHH.multiControlUnitary_entry]
  by_cases hr : r=r'
  · subst r'
    cases s <;> cases s' <;> by_cases hf : HKOT23.BHH.controlsTrue r=true <;>
      simp [HKOT23.BHH.barencoRegisterEquiv_symm_inl,HKOT23.BHH.barencoRegisterEquiv_symm_inr,HKOT23.BHH.controlsTrue_cons,
        HKOT23.BHH.blockDiagonalMatrix,Matrix.fromBlocks,Fin.cons_inj,Matrix.one_apply,hf]
  · cases s <;> cases s' <;>
      simp [HKOT23.BHH.barencoRegisterEquiv_symm_inl,HKOT23.BHH.barencoRegisterEquiv_symm_inr,HKOT23.BHH.controlsTrue_cons,
        HKOT23.BHH.blockDiagonalMatrix,Matrix.fromBlocks,Fin.cons_inj,Matrix.one_apply,hr]
