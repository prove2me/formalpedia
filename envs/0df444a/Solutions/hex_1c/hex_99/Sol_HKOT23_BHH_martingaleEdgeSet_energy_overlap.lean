-- Prove2me | solution 1 for HKOT23.BHH.martingaleEdgeSet_energy_overlap
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:58.01748+00:00
-- url     : https://prove2.me/submissions/cc8becfc-f290-48fe-9450-af682886b5c0

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_61.hex_39.Thm_HKOT23_BHH_backwardWindow_overlap
import Theorems.hex_6f.hex_f9.Thm_HKOT23_BHH_bounded_window_sum
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH









theorem martingaleEdgeSet_subset_window (N ell : ℕ) (i : Fin N) :
    martingaleEdgeSet N ell i ⊆ backwardWindow N (2*ell) i := by
  intro j hj
  simp only [martingaleEdgeSet] at hj
  split_ifs at hj with hi
  · simp only [prefixEdgeSet,Finset.mem_filter,Finset.mem_univ,true_and] at hj
    simp only [backwardWindow,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor <;> omega
  · simp only [backwardWindow,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    exact ⟨hj.1,by omega⟩



variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]













end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (N ell : ℕ) (f : Fin N → ℝ)
    (hf : ∀ j,0 ≤ f j) :
    (∑ i,∑ j ∈ HKOT23.BHH.martingaleEdgeSet N ell i,f j) ≤ (2*ell:ℕ)*(∑ j,f j) := by
  calc
    _ ≤ ∑ i,∑ j ∈ HKOT23.BHH.backwardWindow N (2*ell) i,f j := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (HKOT23.BHH.martingaleEdgeSet_subset_window N ell i) (fun j _ _ => hf j)
    _ ≤ _ := HKOT23.BHH.bounded_window_sum _ f hf (2*ell:ℕ)
      (fun j => by exact_mod_cast HKOT23.BHH.backwardWindow_overlap N (2*ell) j)
