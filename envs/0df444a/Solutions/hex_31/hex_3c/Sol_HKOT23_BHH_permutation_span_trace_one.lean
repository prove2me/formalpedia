-- Prove2me | solution 1 for HKOT23.BHH.permutation_span_trace_one
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:00:27.191942+00:00
-- url     : https://prove2.me/submissions/b48dd7af-1a20-4b97-a24b-da5bd7dfa805

import Definitions.hex_07.hex_ea.Def_HKOT23Verified_HKOT23PermutationCommutant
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_2e.hex_de.Thm_HKOT23_BHH_left_fixed_group_span_scalar_sum
import Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)

theorem solution {d : ℕ} (hd : 0 < d) (r : ℕ)
    (M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hspan : M ∈ Submodule.span ℂ (Set.range (permutationOp d r)))
    (hfix : ∀ π : Equiv.Perm (Fin r),permutationOp d r π*M=M)
    (htrace : M.trace=1) :
    M=(1/(∏ j : Fin r,((d:ℝ)+(j:ℕ)))) • ∑ π : Equiv.Perm (Fin r),permutationOp d r π := by
  classical
  obtain ⟨c,hc⟩ := HKOT23.BHH.left_fixed_group_span_scalar_sum (HKOT23.BHH.tensorPermutationHom d r) M hspan hfix
  change M=c • ∑ π : Equiv.Perm (Fin r),permutationOp d r π at hc
  have hD : (∏ j : Fin r,((d:ℝ)+(j:ℕ))) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro j _
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    positivity
  have hDC : (((∏ j : Fin r,((d:ℝ)+(j:ℕ))):ℝ):ℂ) ≠ 0 := by exact_mod_cast hD
  rw [hc,Matrix.trace_smul,Matrix.trace_sum,HKOT23.PermutationTrace.trace_permutation_sum_local] at htrace
  change c*(((∏ j : Fin r,((d:ℝ)+(j:ℕ))):ℝ):ℂ)=1 at htrace
  have hc' : c=1/(((∏ j : Fin r,((d:ℝ)+(j:ℕ))):ℝ):ℂ) := (eq_div_iff hDC).mpr htrace
  rw [hc,hc']
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul]
