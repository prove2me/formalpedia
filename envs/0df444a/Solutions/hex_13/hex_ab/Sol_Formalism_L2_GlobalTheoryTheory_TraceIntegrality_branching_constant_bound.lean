-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_constant_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:00.614697+00:00
-- url     : https://prove2.me/submissions/5f0439fc-fb96-401d-9401-af642f88a040

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Theorems.hex_73.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dimV_pos
import Theorems.hex_0e.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_spread_eq
import Theorems.hex_46.hex_53.Thm_Formalism_BranchingDeterminantCap_capacity_constant_bound
import Theorems.hex_52.hex_cf.Thm_Formalism_BranchingDeterminantCap_interlaceIdentities
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (n : ℕ) (lt : DomWeight (n + 1)) (sg : DomWeight n) (hI : Interlace lt sg) :
    (((Formalism.BranchingDeterminantCap.cCap lt.w sg.w : ℤ) : ℝ) ^ 2) * dimV lt.w ≤
      Real.exp (2 * n * Real.log (lt.spread : ℝ) * (∑ i : Fin n, (min (lenP lt i) (baseWeightDifference lt sg) : ℝ)) +
        Real.log (dimV lt.w)) := by
  have hI' : Formalism.BranchingDeterminantCap.Interlace lt.w sg.w := fun i => ⟨(hI i).2, (hI i).1⟩
  obtain ⟨_, hc⟩ := Formalism.BranchingDeterminantCap.capacity_constant_bound n lt.w sg.w hI'
  have hd1 : 0 ≤ Formalism.BranchingDeterminantCap.d1 lt.w sg.w := (Formalism.BranchingDeterminantCap.interlaceIdentities n lt.w sg.w hI').2.2.2.1
  have hsum : (∑ i : Fin n, (min (lenP lt i) (baseWeightDifference lt sg) : ℝ)) = ((Formalism.BranchingDeterminantCap.d1 lt.w sg.w : ℤ) : ℝ) := by
    unfold Formalism.BranchingDeterminantCap.d1 Formalism.BranchingDeterminantCap.d0 lenP baseWeightDifference
    push_cast
    rfl
  have hpos := dimV_pos lt
  rw [Real.exp_add, Real.exp_log hpos]
  apply mul_le_mul_of_nonneg_right _ hpos.le

  set c := Formalism.BranchingDeterminantCap.cCap lt.w sg.w with hcdef
  set k := n * (Formalism.BranchingDeterminantCap.d1 lt.w sg.w).toNat with hk
  set W : ℤ := lt.w 0 - lt.w (Fin.last n) + ((n : ℤ) + 1) with hW
  have hanti : lt.w (Fin.last n) ≤ lt.w 0 := lt.anti (Fin.zero_le _)
  have hWpos : 0 < W := by omega
  have hBW : (lt.w 0 - lt.w (Fin.last n) + (n : ℤ) - 1) ^ k ≤ W ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, pow_zero]
    · have hn : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.pos_iff_ne_zero.mp h0))
      exact pow_le_pow_left₀ (by omega) (by omega) k
  have hcZ : c ^ 2 ≤ W ^ (2 * k) := by
    rw [pow_mul', ← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg c) (hc.trans hBW) 2
  have hcR : ((c : ℝ)) ^ 2 ≤ (W : ℝ) ^ (2 * k) := by exact_mod_cast hcZ
  refine hcR.trans (le_of_eq ?_)
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hWR, hsum, spread_eq, ← hW]
  congr 1
  have hkR : ((k : ℕ) : ℝ) = (n : ℝ) * ((Formalism.BranchingDeterminantCap.d1 lt.w sg.w : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    congr 1
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hd1)
    rw [← h2, Int.cast_natCast]
  push_cast
  rw [hkR]
  ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
