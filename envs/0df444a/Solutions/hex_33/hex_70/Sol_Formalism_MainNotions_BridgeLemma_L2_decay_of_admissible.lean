-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L2_decay_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:12:42.240831+00:00
-- url     : https://prove2.me/submissions/0d849eb2-825d-4cca-9176-362e9d1d6778

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_13.hex_94.Thm_Formalism_MainNotions_BridgeLemma_weight_admissible_mono
import Theorems.hex_90.hex_53.Thm_Formalism_MainNotions_BridgeLemma_constant_bound_mono
import Theorems.hex_da.hex_2e.Thm_Formalism_MainNotions_BridgeLemma_weightStatement_holds
import Theorems.hex_8f.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_rank_eq_two_mul_add_two
import Theorems.hex_89.hex_69.Thm_Formalism_MainNotions_BridgeLemma_threshold_bound_even_decay
import Theorems.hex_b8.hex_d1.Thm_Formalism_MainNotions_BridgeLemma_L2_decay_pointwise_estimate
import Theorems.hex_98.hex_2a.Thm_Formalism_MainNotions_BridgeLemma_cell_G_pos
import Theorems.hex_55.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_cell_ne_of_mem
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_0e.hex_55.Thm_Formalism_MainNotions_BridgeLemma_one_le_lossV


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
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A Cn C1 CPT CDl Cc Cpr C Ch : ℝ)
    (hCn : 0 ≤ Cn) (hCpr : Cpr ≤ Cn) (hC : max CPT 0 + max Cc 0 + 6 ≤ C) (hCh0 : 0 ≤ Ch) (hCh : CDl ≤ Ch)
    (hA1 : VanishingOnXAndXPlusBranching.adm1 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CPT)
    (hA2 : VanishingOnXAndXPlusBranching.adm2 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CDl)
    (hP1 : VanishingOnXAndXPlusBranching.Conclusion1 D large₂ C' Cl Cg cb Cu cT CT C0 C1 Cc) :
    L2WithSizeDecay D large₂ C' Cl Cg cb Cu cT CT C0 A C1 Cpr C Ch := by
  intro τ w w' hTT θ hθ W hGW S hGS hdeg γ p hRel θ' hθ' νR hν hHyp q hq
  have hL2 := weightStatement_holds D large₂ C' Cl Cg cb Cu cT CT C0 A Cn C1 CPT Cc C hCn hC hA1 hP1 τ w w' hTT θ hθ W hGW S hGS hdeg
    γ p hRel θ' hθ' νR hν hHyp
  beta_reduce at hL2
  have hb := one_le_b large₂
  have hGW2 := hGW
  obtain ⟨_, _, hz, hz', hTz, hTz', _⟩ := hGW2
  have hT : 0 < Tr D w := by
    unfold Tr; exact_mod_cast hTT.1.pos
  have hT' : 0 < Tr D w' := by
    unfold Tr; exact_mod_cast hTT.2.1.pos
  have hG : 0 < Gf D.R.k D.R.rS W.z W.z' γ :=
    cell_G_pos D hRel hz hz' (by rw [hTz]; exact hT) (by rw [hTz']; exact hT')
  have hC0 : 0 ≤ C := by
    have := le_max_right CPT 0
    have := le_max_right Cc 0
    linarith
  have hloss0 : 0 ≤ lossV large₂.sc.b C D.R.m W.z W.z' γ p :=
    le_trans zero_le_one (one_le_lossV large₂.sc.b D.R.m W.z W.z' γ p hb hC0 hG (fun l hl => cell_ne_of_mem D hRel l hl))
  have hti0 : 0 ≤ (tvPr D τ w' ^ D.R.k)⁻¹ := inv_nonneg.2 (D.R.k_even.pow_nonneg _)
  have hZ : 0 ≤ lossV large₂.sc.b C D.R.m W.z W.z' γ p * (tvPr D τ w' ^ D.R.k)⁻¹ := mul_nonneg hloss0 hti0
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hH1 : 1 ≤ scalePowQuadraticExponent D large₂ Ch := by
    unfold scalePowQuadraticExponent; exact Real.one_le_rpow hb (by positivity)
  have hBH : large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) ≤ scalePowQuadraticExponent D large₂ Ch := by
    unfold scalePowQuadraticExponent
    exact Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right hCh (by positivity))
  have hd0 : ‖Dmin D.R.k D.R.rS W.z W.z' γ 0‖ ≤ scalePowQuadraticExponent D large₂ Ch := by
    have : Dmin D.R.k D.R.rS W.z W.z' γ 0 = 1 := by
      unfold Dmin
      exact Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)
    rw [this, norm_one]; exact hH1
  unfold sizeV
  refine threshold_bound_even_decay D.R.rS q (fun l => ‖Dmin D.R.k D.R.rS W.z W.z' γ l‖) (scalePowQuadraticExponent D large₂ Ch)
    (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2)) _ _ hH1 hd0 (Real.rpow_nonneg (by linarith) _) hBH hZ hL2 (fun l => ?_)
  have hle : (l : ℕ) ≤ D.R.rS + 1 := Nat.le_of_lt_succ l.isLt
  have hlm : ((l : ℕ) : ℝ) ≤ D.R.m := by
    have := rank_eq_two_mul_add_two D
    exact_mod_cast (by omega : (l : ℕ) ≤ D.R.m)
  have hrange : (q : ℝ) * ((l : ℕ) : ℝ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 := by
    have h1 : (q : ℝ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 2 :=
      le_trans hq (by gcongr)
    calc (q : ℝ) * ((l : ℕ) : ℝ) ≤ (Cn * D.R.k * (D.R.m : ℝ) ^ 2) * D.R.m :=
          mul_le_mul h1 hlm (Nat.cast_nonneg _) (by positivity)
      _ = Cn * D.R.k * (D.R.m : ℝ) ^ 3 := by ring
  have hcore := L2_decay_pointwise_estimate D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 (max CPT 0) CDl (max Cc 0) C (le_max_right _ _)
    (le_max_right _ _) hC (weight_admissible_mono D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CPT _ (le_max_left _ _) hA1) hA2
    (constant_bound_mono D large₂ C' Cl Cg cb Cu cT CT C0 C1 Cc _ (le_max_left _ _) hP1) hHyp.1 τ w w' hTT θ hθ W hGW S hGS hdeg
    γ p hRel θ' hθ' νR hν (l : ℕ) hle q hrange
  have hDe : DminN W.z W.z' γ (l : ℕ) = Dmin D.R.k D.R.rS W.z W.z' γ l := by
    unfold DminN; rw [dif_pos l.isLt]
  rw [hDe] at hcore
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ W.Wp)) with hd | hd
  · rw [← hd, div_zero, zero_mul]
    exact mul_nonneg hZ (by positivity)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    calc _ ≤ _ := hcore
      _ = _ := by ring
end Formalism.MainNotions.BridgeLemma
