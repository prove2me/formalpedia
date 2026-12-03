-- Prove2me | solution 1 for HKOT23.BHH.multiControlUnitary_recursion
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:48.444512+00:00
-- url     : https://prove2.me/submissions/d6a2f89e-311a-444a-b6c7-3041d336707f

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_6a.hex_1a.Thm_HKOT23_BHH_borrowedControlUnitary_coordinates
import Theorems.hex_9b.hex_ba.Thm_HKOT23_BHH_borrowedFlip_coordinates
import Theorems.hex_26.hex_c5.Thm_HKOT23_BHH_multiControlUnitary_coordinates
import Theorems.hex_a5.hex_42.Thm_HKOT23_BHH_skipBorrowedControl_coordinates
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- The block-matrix identity behind the recursive controlled-unitary
construction in Barenco et al. The two summands label the borrowed
control bit; `flag` is the conjunction of the other controls. -/
theorem barenco_recursive_control_blocks {I : Type*} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) (flag : Bool) :
    (if flag then Matrix.fromBlocks V.val 0 0 V.val else (1:Matrix (I ⊕ I) (I ⊕ I) ℂ))*
      (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
      (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val.conjTranspose)*
      (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
      (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val)=
      Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (if flag then V.val*V.val else 1) := by
  have hL : V.val.conjTranspose*V.val=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
  have hR : V.val*V.val.conjTranspose=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
  cases flag <;> simp only [Bool.false_eq_true,if_false,if_true,one_mul,mul_one,
    Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,hL,hR]



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (n : ℕ) (U V : Matrix.unitaryGroup Bool ℂ)
    (hV : V*V=U) :
    HKOT23.BHH.multiControlUnitary (n+1) U=
      HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (1:Fin (n+2))) (HKOT23.BHH.multiControlUnitary n V)*
        HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
          (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)*
        HKOT23.BHH.borrowedControlUnitary n V⁻¹*
        HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
          (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)*
        HKOT23.BHH.borrowedControlUnitary n V := by
  classical
  let F := section5_reindex_hom (HKOT23.BHH.barencoRegisterEquiv n)
  apply Subtype.ext
  apply F.injective
  change F (HKOT23.BHH.multiControlUnitary (n+1) U).val=
    F ((HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (1:Fin (n+2))) (HKOT23.BHH.multiControlUnitary n V)).val*
      (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
        (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)).val*
      (HKOT23.BHH.borrowedControlUnitary n V⁻¹).val*
      (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
        (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)).val*
      (HKOT23.BHH.borrowedControlUnitary n V).val)
  simp only [map_mul]
  have htarget := HKOT23.BHH.multiControlUnitary_coordinates n U
  have ha := HKOT23.BHH.skipBorrowedControl_coordinates n V
  have hb := HKOT23.BHH.borrowedFlip_coordinates n
  have hc := HKOT23.BHH.borrowedControlUnitary_coordinates n V⁻¹
  have hd := HKOT23.BHH.borrowedControlUnitary_coordinates n V
  change F (HKOT23.BHH.multiControlUnitary (n+1) U).val=_ at htarget
  change F (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (1:Fin (n+2))) (HKOT23.BHH.multiControlUnitary n V)).val=_ at ha
  change F (HKOT23.BHH.registerEmbeddingHom (Fin.succAboveEmb (0:Fin (n+2)))
    (HKOT23.BHH.multiControlUnitary n ⟨pauliX,pauliX_mem_unitaryGroup⟩)).val=_ at hb
  change F (HKOT23.BHH.borrowedControlUnitary n V⁻¹).val=_ at hc
  change F (HKOT23.BHH.borrowedControlUnitary n V).val=_ at hd
  rw [htarget,ha,hb,hc,hd]
  simp only [HKOT23.BHH.blockDiagonalMatrix_mul]
  apply congrArg HKOT23.BHH.blockDiagonalMatrix
  funext r
  have he := HKOT23.BHH.barenco_recursive_control_blocks V (HKOT23.BHH.controlsTrue r)
  have hv : V.val*V.val=U.val := congrArg Subtype.val hV
  rw [hv] at he
  exact he.symm
