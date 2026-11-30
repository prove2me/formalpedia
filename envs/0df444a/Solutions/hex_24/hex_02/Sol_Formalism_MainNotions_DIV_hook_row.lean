-- Prove2me | solution 1 for Formalism.MainNotions.DIV.hook_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:23.949017+00:00
-- url     : https://prove2.me/submissions/3520ed18-fa55-421a-8897-6f220dca009e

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
import Theorems.hex_0e.hex_e0.Thm_Formalism_MainNotions_DIV_prod_Icc_one_eq_factorial
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution (n i : ℕ) (z : ℕ → ℕ) (hmono : ∀ i l, i < l → l < n → z l ≤ z i) :
    ∏ l ∈ Finset.Ioo i n, (z i - z l + l - i) ≤ (z i + n - 1 - i).factorial := by
  rw [← prod_Icc_one_eq_factorial]
  have hinj : ∀ l ∈ Finset.Ioo i n, ∀ l' ∈ Finset.Ioo i n,
      z i - z l + l - i = z i - z l' + l' - i → l = l' := by
    intro l hl l' hl' h
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
    obtain ⟨h1', h2'⟩ := Finset.mem_Ioo.mp hl'
    have a1 := hmono i l h1 h2
    have a2 := hmono i l' h1' h2'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hmono l l' hlt h2'
      omega
    · have := hmono l' l hlt h2
      omega
  calc ∏ l ∈ Finset.Ioo i n, (z i - z l + l - i)
      = ∏ x ∈ (Finset.Ioo i n).image (fun l => z i - z l + l - i), x :=
        (Finset.prod_image (f := fun x => x) hinj).symm
    _ ≤ ∏ x ∈ Finset.Icc 1 (z i + n - 1 - i), x := by
        refine Finset.prod_le_prod_of_subset_of_one_le' ?_ (fun x hx _ => (Finset.mem_Icc.mp hx).1)
        intro x hx
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hl
        have a1 := hmono i l h1 h2
        rw [Finset.mem_Icc]
        omega
end Formalism.MainNotions.DIV
