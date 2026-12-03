-- Prove2me | solution 1 for HKOT23.BHH.subgroup_eq_top_of_twoLevel
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:17.797012+00:00
-- url     : https://prove2.me/submissions/f740727a-bba7-4e12-987d-436376a98453

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_5b.hex_1d.Thm_HKOT23_BHH_fix_finite_columns
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K) : K=⊤ := by
  classical
  apply top_unique
  intro U _
  obtain ⟨W,hW,hfixed⟩ := HKOT23.BHH.fix_finite_columns K hK Finset.univ U
  have he : W*U=1 := by
    apply Subtype.ext
    ext i j
    have hh := congrFun (hfixed j (Finset.mem_univ _)) i
    simpa [Pi.single_apply,Matrix.one_apply,eq_comm] using hh
  have hu : U=W⁻¹ := eq_inv_of_mul_eq_one_right he
  rw [hu]
  exact K.inv_mem hW
