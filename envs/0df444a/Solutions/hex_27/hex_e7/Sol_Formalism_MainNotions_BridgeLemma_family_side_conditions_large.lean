-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_side_conditions_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:34:49.592246+00:00
-- url     : https://prove2.me/submissions/8b66efa9-5661-49bd-b1c5-4bf7628bbec0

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
import Theorems.hex_8f.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_rank_eq_two_mul_add_two
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_29.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_ev_k
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_38.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_lt_of
import Theorems.hex_b6.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_sc_L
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C δ : ℝ) (hδ : 0 < δ) : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
    C ≤ (Fm.D x i).R.k ∧ ((Fm.D x i).R.rS : ℝ) + 2 ≤ δ * (Fm.D x i).R.k := by
  obtain ⟨a, _, ha⟩ := ev_k Fm C
  obtain ⟨a', _, ha'⟩ := ev_m Fm (1 / δ)
  refine ⟨max a a', fun x hx hx1 i => ⟨ha x (le_trans (le_max_left _ _) hx) i, ?_⟩⟩
  have hm := ha' x (le_trans (le_max_right _ _) hx) i
  have hkm := (Fm.params x hx1 i).k_ge_m2L
  have hL : 1 ≤ (Fm.L x i).sc.L := by
    rw [sc_L Fm hx1]
    exact Real.one_le_rpow (one_lt_of Fm hx1).le (eps_pos Fm).le
  have hmr : ((Fm.D x i).R.m : ℝ) = 2 * ((Fm.D x i).R.rS : ℝ) + 2 := by exact_mod_cast rank_eq_two_mul_add_two (Fm.D x i)
  have hr0 : (0 : ℝ) ≤ (Fm.D x i).R.rS := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < (Fm.D x i).R.m := by rw [hmr]; positivity
  have h1 : 1 ≤ δ * (Fm.D x i).R.m := by
    rw [div_le_iff₀ hδ] at hm; linarith
  have h2 : ((Fm.D x i).R.m : ℝ) ^ 2 ≤ (Fm.D x i).R.k :=
    le_trans (le_mul_of_one_le_right (by positivity) hL) hkm
  have h3 : ((Fm.D x i).R.m : ℝ) ≤ δ * ((Fm.D x i).R.m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 hm0.le
    nlinarith
  have h4 : δ * ((Fm.D x i).R.m : ℝ) ^ 2 ≤ δ * (Fm.D x i).R.k := mul_le_mul_of_nonneg_left h2 hδ.le
  linarith
end Formalism.MainNotions.BridgeLemma
