-- Prove2me | solution 1 for GlobalTheory.GlobFnsDvrChecks.premises_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:04.012036+00:00
-- url     : https://prove2.me/submissions/f9a3064a-c34f-4317-96ed-c2c59471fbdf

import Mathlib
import Definitions.hex_80.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobFnsDvrPf
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_55.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnimodularSolTwoTorsion
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotSurjectiveSplitTorus
import Theorems.hex_36.hex_3a.Thm_GlobalTheory_Models_EllipticModel_not_isIso_tensorTriple
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_Models_EllipticModel_not_mono_toSpec
import Theorems.hex_a4.hex_59.Thm_GlobalTheory_Models_isProper_tensorTriple
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_WeierstrassCurve_isAbelianScheme_schemeOver
import Theorems.hex_b0.hex_4d.Thm_GlobalTheory_exists_grpObj_weierstrass
import Theorems.hex_b0.hex_c7.Thm_P2M_GlobalTheory_Models_EllipticModel_isUnit_curve___0992a64fd32f
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GlobFnsDvrChecks
namespace GlobalTheory.GlobFnsDvrChecks
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) :
    IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[3]) ℤ_[3] ∧ ∃ t : SAB H (Sp ℤ_[3]),
      IsProper ((Over.pullback (spMap (algebraMap ℤ_[3] (FractionRing ℤ_[3])))).obj t.G).hom ∧ ¬ IsIso t.G.hom := by
  open GlobalTheory.Models GlobalTheory.Models.EllipticModel GlobalTheory.WeierstrassCurve in
  obtain ⟨_, hc, -⟩ := GlobalTheory.exists_grpObj_weierstrass _ curve isUnit_curve_Δ
  open GlobalTheory.Models GlobalTheory.Models.EllipticModel GlobalTheory.WeierstrassCurve in
  have hA := isAbelianScheme_schemeOver _ curve isUnit_curve_Δ hc
  refine ⟨inferInstance, GlobalTheory.Models.tensorTriple H _ hA, ?_,
    GlobalTheory.Models.EllipticModel.not_isIso_tensorTriple H _ hA GlobalTheory.Models.EllipticModel.not_mono_toSpec⟩
  have := GlobalTheory.Models.isProper_tensorTriple (H := H) _ hA
  exact inferInstanceAs (IsProper (pullback.snd _ _))
end GlobalTheory.GlobFnsDvrChecks
