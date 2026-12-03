-- Prove2me | solution 1 for HKOT23.BHH.matrix_tensor_commutant_mem_permutation_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:09:40.104409+00:00
-- url     : https://prove2.me/submissions/a49e733e-593b-487c-8f18-bec8ce72cbd1

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_1b.hex_b2.Thm_HKOT23_BHH_permutation_commutant_mem_matrix_tensor_span
import Theorems.hex_5a.hex_4a.Thm_HKOT23_BHH_tensor_permutation_double_commutant
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem solution {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ A : Matrix (Fin d) (Fin d) ℂ,tensorPower A r*T=T*tensorPower A r) :
    T ∈ Submodule.span ℂ (Set.range (permutationOp d r)) := by
  classical
  apply HKOT23.BHH.tensor_permutation_double_commutant T
  intro S hS
  apply (commute_iff_eq _ _).mpr
  have hs := HKOT23.BHH.permutation_commutant_mem_matrix_tensor_span S hS
  clear hS
  induction hs using Submodule.span_induction with
  | mem S hS => obtain ⟨A,rfl⟩ := hS; exact hT A
  | zero => simp
  | add X Y hX hY ihX ihY => simp only [add_mul,mul_add,ihX,ihY]
  | smul c X hX ih => simp only [Matrix.smul_mul,Matrix.mul_smul,ih]
