-- Prove2me | solution 1 for HKOT23.BHH.multiControlUnitary_mem_smallGate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:58.520046+00:00
-- url     : https://prove2.me/submissions/c23c80e4-7239-4eb2-898f-79b5f418ebc9

import Definitions.hex_d1.hex_3f.Def_HKOT23Verified_HKOT23BarencoRegisterCoordinates
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_41.Thm_HKOT23_BHH_multiControlUnitary_recursion
import Theorems.hex_df.hex_6c.Thm_HKOT23_BHH_registerEmbedding_preserves_generation
import Theorems.hex_d8.hex_ac.Thm_HKOT23_BHH_smallGateGeneratedGroup_base
import Theorems.hex_80.hex_ac.Thm_HKOT23_BHH_unitary_square_root
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives

namespace HKOT23.BHH



theorem borrowedControlUnitary_mem_smallGate (n : ℕ) (V : Matrix.unitaryGroup Bool ℂ) :
    borrowedControlUnitary n V ∈ smallGateGeneratedGroup (n+2) := by
  apply Subgroup.subset_closure
  let a := ctrlGate1App V.val V.property (1:Fin (n+2)) 0 (Fin.zero_ne_one' (n := n+1)).symm
  refine ⟨2,by decide,by decide,⟨a.gate.mat,a.mem.1⟩,a.wires,?_⟩
  rfl





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ) :
    HKOT23.BHH.multiControlUnitary n U ∈ HKOT23.BHH.smallGateGeneratedGroup (n+1) := by
  induction n generalizing U with
  | zero =>
    rw [HKOT23.BHH.smallGateGeneratedGroup_base (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)]
    exact Subgroup.mem_top _
  | succ n ih =>
    obtain ⟨V,hV⟩ := HKOT23.BHH.unitary_square_root U
    rw [HKOT23.BHH.multiControlUnitary_recursion n U V hV]
    have ha := HKOT23.BHH.registerEmbedding_preserves_generation (Fin.succAboveEmb (1:Fin (n+2))) (ih V)
    have hb := HKOT23.BHH.registerEmbedding_preserves_generation (Fin.succAboveEmb (0:Fin (n+2)))
      (ih ⟨pauliX,pauliX_mem_unitaryGroup⟩)
    have hc := HKOT23.BHH.borrowedControlUnitary_mem_smallGate n V⁻¹
    have hd := HKOT23.BHH.borrowedControlUnitary_mem_smallGate n V
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ ha hb) hc) hb) hd
