-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.weight_admissible_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:58.42881+00:00
-- url     : https://prove2.me/submissions/e1d6b2b8-1dc3-432b-bb89-1df7ba467c0c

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
import Theorems.hex_46.hex_62.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base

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
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 C C₂ : ℝ) (h : C ≤ C₂)
    (hA : VanishingOnXAndXPlusBranching.adm1 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C) : VanishingOnXAndXPlusBranching.adm1 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C₂ := by
  intro hH τ w w' hTT θ hθ W hGW lam' hl S hGS μsec hμ γ p hRel θ' hθ' νR hν
  refine le_trans (hA hH τ w w' hTT θ hθ W hGW lam' hl S hGS μsec hμ γ p hRel θ' hθ' νR hν) ?_
  have hb := one_le_scale_base large₂
  have h1 : large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) ≤ large₂.sc.b ^ (C₂ * (D.R.m : ℝ) ^ 4) :=
    Real.rpow_le_rpow_of_exponent_le hb (by gcongr)
  have h2 : (max 1 (Gf D.R.k D.R.rS W.z W.z' γ)⁻¹) ^ (C * (D.R.m : ℝ) ^ 2) ≤
      (max 1 (Gf D.R.k D.R.rS W.z W.z' γ)⁻¹) ^ (C₂ * (D.R.m : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by gcongr)
  gcongr
end Formalism.MainNotions.BridgeLemma
