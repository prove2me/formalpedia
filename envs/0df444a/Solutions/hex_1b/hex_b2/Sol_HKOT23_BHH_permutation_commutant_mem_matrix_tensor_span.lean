-- Prove2me | solution 1 for HKOT23.BHH.permutation_commutant_mem_matrix_tensor_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:32.515387+00:00
-- url     : https://prove2.me/submissions/a90dba30-a6e6-4e36-bcde-c06c03c126a2

import Definitions.hex_fb.hex_2f.Def_HKOT23Verified_HKOT23TensorPowerCommutantSpan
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
import Theorems.hex_f4.hex_67.Thm_HKOT23_BHH_permutation_commute_iff_entries
import Theorems.hex_91.hex_91.Thm_HKOT23_BHH_symmetric_word_function_mem_tensor_span
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower permutationOp)

theorem solution {d r : ℕ}
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hM : ∀ π : Equiv.Perm (Fin r),Commute (permutationOp d r π) M) :
    M ∈ Submodule.span ℂ (Set.range (fun A : Matrix (Fin d) (Fin d) ℂ => tensorPower A r)) := by
  classical
  let f := fun w : Fin r → Fin d × Fin d => M (fun k => (w k).1) (fun k => (w k).2)
  have hsym (π : Equiv.Perm (Fin r)) (w : Fin r → Fin d × Fin d) : f (w ∘ π)=f w :=
    (HKOT23.BHH.permutation_commute_iff_entries π M).mp (hM π) (fun k => (w k).1) (fun k => (w k).2)
  have hf := HKOT23.BHH.symmetric_word_function_mem_tensor_span r f hsym
  let L := HKOT23.BHH.matrixFromPairedWordFunction d r
  have hm := Submodule.mem_map_of_mem (f := L) hf
  rw [Submodule.map_span] at hm
  have hs : L '' Set.range (fun x : Fin d × Fin d → ℂ => fun w : Fin r → Fin d × Fin d => ∏ i,x (w i)) ⊆
      Set.range (fun A : Matrix (Fin d) (Fin d) ℂ => tensorPower A r) := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨Matrix.of (fun i j => x (i,j)),rfl⟩
  exact (Submodule.span_mono hs) hm
