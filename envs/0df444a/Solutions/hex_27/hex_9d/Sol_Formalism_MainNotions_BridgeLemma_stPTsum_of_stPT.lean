-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.stPTsum_of_stPT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:50.317257+00:00
-- url     : https://prove2.me/submissions/2a34ddd4-ec33-483e-8ea5-fea2202a0563

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Theorems.hex_91.hex_37.Thm_Formalism_MainNotions_BridgeLemma_hsNormSq_nonneg
import Theorems.hex_10.hex_56.Thm_Formalism_MainNotions_BridgeLemma_hsNormSq_sum_le
import Theorems.hex_c7.hex_93.Thm_Formalism_MainNotions_BridgeLemma_jhUnit_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass MeasureTheory Formalism.QuantumDeterminants
open scoped ENNReal InnerProductSpace
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C' Cl Cg cb Cu cT CT C0 Cn C1 C : ℝ)
    (h : stPT D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C) : stPTsum D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C := by
  intro h0 τ w w' hTT θ hθ W hW ι _ lams As a hl μsec hsec γ p hrel θ' hθ' νR hν
  have hb : 0 < large₂.sc.b := Real.exp_pos _
  set B : ℝ := large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) *
    (max 1 (Gf D.R.k D.R.rS W.z W.z' γ)⁻¹) ^ (C * (D.R.m : ℝ) ^ 2) with hBdef
  have hB : 0 ≤ B := by
    have : (0 : ℝ) < max 1 (Gf D.R.k D.R.rS W.z W.z' γ)⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  set wt : ℝ := ptWeight D.R.k D.R.rS (Tr D w) (Tr D w') p with hwt
  have hi : ∀ i, wt * hsNormSq (jhUnit D w w' (As i) μsec νR γ) ≤ B := fun i =>
    jhUnit_le D w w' (As i) μsec νR γ wt B hB
      (h h0 τ w w' hTT θ hθ W hW (lams i) (hl i).1 (As i) (hl i).2 μsec hsec γ p hrel θ' hθ' νR hν)
  rcases le_or_gt wt 0 with hw | hw
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hw (hsNormSq_nonneg _)) (by positivity)
  · have hi' : ∀ i, hsNormSq (jhUnit D w w' (As i) μsec νR γ) ≤ B / wt := fun i => by
      rw [le_div_iff₀ hw, mul_comm]; exact hi i
    have := hsNormSq_sum_le a (fun i => jhUnit D w w' (As i) μsec νR γ) (B / wt) (by positivity) hi'
    calc wt * hsNormSq (∑ i, a i • jhUnit D w w' (As i) μsec νR γ)
        ≤ wt * (B / wt * (∑ i, ‖a i‖) ^ 2) := mul_le_mul_of_nonneg_left this hw.le
      _ = B * (∑ i, ‖a i‖) ^ 2 := by field_simp
end Formalism.MainNotions.BridgeLemma
