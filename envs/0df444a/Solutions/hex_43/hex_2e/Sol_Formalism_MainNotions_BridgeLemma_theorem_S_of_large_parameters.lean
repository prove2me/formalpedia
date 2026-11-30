-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_of_large_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:29:53.095407+00:00
-- url     : https://prove2.me/submissions/9c6484e4-d52e-4e47-bf80-094000f6cab7

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_4a.hex_78.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_of_numerical_inequalities
import Theorems.hex_49.hex_21.Thm_Formalism_MainNotions_BridgeLemma_assembly_numerics_of_large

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C0 C' Cl Cg cb Cu cT CT : ℝ) (ca : AdmissibleBoundsFromSource.AdmC) (hCl : 2 < Cl)
    (hk1 : 2 * (1030 * ca.CA + 3) ≤ (D.R.k : ℝ)) (hk2 : 3000 ≤ (D.R.k : ℝ)) (hk3 : ca.CA' ≤ (D.R.k : ℝ) ^ ca.c5)
    (hk4 : 1 ≤ ca.cL * Real.log D.R.k) (hk5 : 1 ≤ ca.cN * Real.log D.R.k)
    (hb : 13 + 8 * ca.CA + 8 * ca.Ce ≤ large₂.sc.b) : AdmissibleBoundsFromSource.IntegralityFromMetric D large₂ C0 C' Cl Cg cb Cu cT CT ca := by
  intro hOk hG hH hA
  have hC' : 1 ≤ C' := by
    have h1 : 8 * large₂.CGam ≤ C' := hH.2.1.1
    have h2 : 0 ≤ ca.CE := hOk.2.2.2.2.2.2.1
    have h3 : ca.CE ≤ max ca.CE ca.CN := le_max_left _ _
    unfold AdmissibleBoundsFromSource.GamDef at hG
    linarith
  exact theorem_S_of_numerical_inequalities D large₂ C0 C' Cl Cg cb Cu cT CT ca hOk hC' hCl hH hA
    (assembly_numerics_of_large D large₂ C0 C' Cl Cg cb Cu cT CT ca hOk hCl hG hH hk1 hk2 hk3 hk4 hk5 hb)
end Formalism.MainNotions.BridgeLemma
