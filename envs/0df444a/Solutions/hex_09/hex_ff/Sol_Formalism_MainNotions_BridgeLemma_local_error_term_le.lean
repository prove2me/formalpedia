-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.local_error_term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:56.088917+00:00
-- url     : https://prove2.me/submissions/747895cf-8b4e-48fa-acc2-ae390cca95af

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
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r : ℕ) (Ca C δ ν t g : ℝ) (hk : r + 2 ≤ k) (hCa : 0 < Ca) (hCaC : Ca ≤ C) (hCk : C ≤ k)
    (hδ : (r : ℝ) + 2 ≤ δ * k) (hν : 0 ≤ ν) (ht : 0 ≤ t) (hg : 0 ≤ g) :
    Formalism.HermitianLatticeCounting.LatticeSumBounds.xv k r Ca ν t g ≤ ν * t * g⁻¹ ^ (2 * r + 2) * (C / k) ^ (2 * (r : ℝ) * (1 - δ)) := by
  unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.xv Formalism.HermitianLatticeCounting.LatticeSumBounds.expo
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hC : 0 < C := lt_of_lt_of_le hCa hCaC
  have hcast : ((2 * r * (k - 2 - r) : ℕ) : ℝ) = 2 * (r : ℝ) * ((k : ℝ) - 2 - r) := by
    have : k - 2 - r = k - (2 + r) := by omega
    rw [this]
    push_cast [Nat.cast_sub (by omega : 2 + r ≤ k)]
    ring
  have he : 2 * (r : ℝ) * (1 - δ) ≤ ((2 * r * (k - 2 - r) : ℕ) : ℝ) / (k : ℝ) := by
    rw [hcast, le_div_iff₀ hk0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have he0 : 0 ≤ ((2 * r * (k - 2 - r) : ℕ) : ℝ) / (k : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (Ca / (k : ℝ)) ^ (((2 * r * (k - 2 - r) : ℕ) : ℝ) / (k : ℝ)) ≤ (C / (k : ℝ)) ^ (((2 * r * (k - 2 - r) : ℕ) : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hCaC hk0.le) he0
  exact h1.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hk0).2 hCk) he)
end Formalism.MainNotions.BridgeLemma
