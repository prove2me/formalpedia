-- Prove2me | solution 1 for Formalism.MainNotions.DIV.commutation_third_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:52.055877+00:00
-- url     : https://prove2.me/submissions/071a1755-ab69-45aa-9b8f-6567492eadb3

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.DIV
theorem _root_.solution {D : D7} {V : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Lev D} {Am : AmbForm D V.S} (X : Formalism.MainNotions.AbsolutelyIrreducibleSpan.LocV D V Am) (i j : ℕ)
    (hi : i < D.R.m) (hj : j < D.R.m) (τ : D.what₂.Tau) :
    ((2 * (D.R.r + j * D.R.t + i * X.s) + D.R.t + X.s : ℕ) : ℚ) <
      2 * ((D.hc τ).e ⟨j, hj⟩ + X.cInf (D.R.m - i) τ) := by
  have h := X.chi_above (D.R.m - i) (by omega) (by omega) ⟨j, hj⟩ τ
  refine lt_of_le_of_lt ?_ h
  have a : j * D.R.t + D.R.t ≤ D.R.m * D.R.t := by
    calc j * D.R.t + D.R.t = (j + 1) * D.R.t := by ring
      _ ≤ D.R.m * D.R.t := Nat.mul_le_mul_right _ hj
  have b : i * X.s + X.s ≤ D.R.m * X.s := by
    calc i * X.s + X.s = (i + 1) * X.s := by ring
      _ ≤ D.R.m * X.s := Nat.mul_le_mul_right _ hi
  have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
  have e : D.R.m * (D.R.t + X.s + 1) = D.R.m * D.R.t + D.R.m * X.s + D.R.m := by ring
  have h2 : D.R.k + D.R.m * (D.R.t + X.s + 1) ≤ (D.R.k + D.R.m * (D.R.t + X.s + 1)) ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  have h3 : 2 * (D.R.r + j * D.R.t + i * X.s) + D.R.t + X.s ≤ 2 * (D.R.k + D.R.m * (D.R.t + X.s + 1)) ^ 3 := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 h2)
    rw [e]
    omega
  exact_mod_cast h3
end Formalism.MainNotions.DIV
