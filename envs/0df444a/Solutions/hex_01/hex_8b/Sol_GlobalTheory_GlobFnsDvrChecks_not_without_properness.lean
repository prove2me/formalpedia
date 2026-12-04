-- Prove2me | solution 1 for GlobalTheory.GlobFnsDvrChecks.not_without_properness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:46.723345+00:00
-- url     : https://prove2.me/submissions/2fcf2085-045b-4166-af98-22230b90ab24

import Mathlib
import Definitions.hex_80.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobFnsDvrPf
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_55.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsUnimodularSolTwoTorsion
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_50.hex_c4.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotSurjectiveSplitTorus
import Theorems.hex_f2.hex_94.Thm_GlobalTheory_GlobFnsDvrChecks_properness_needed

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
theorem _root_.solution : ¬ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V], IsAdicComplete (IsLocalRing.maximalIdeal V) V →
    ∀ t : SAB H (Sp V), ∀ n : ℕ, Function.Bijective (powObj t.G n).hom.appTop.hom := fun h => by
  obtain ⟨t, ht⟩ := properness_needed GlobalTheory.HostModel.host ℤ_[3]
  exact ht (h _ _ ℤ_[3] inferInstance t 1)
end GlobalTheory.GlobFnsDvrChecks
