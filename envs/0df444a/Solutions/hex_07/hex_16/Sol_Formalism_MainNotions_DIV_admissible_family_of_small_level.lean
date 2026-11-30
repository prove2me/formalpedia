-- Prove2me | solution 1 for Formalism.MainNotions.DIV.admissible_family_of_small_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:58.418925+00:00
-- url     : https://prove2.me/submissions/b894bbab-990d-4e04-82c8-c0c7bdc29d9a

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
import Theorems.hex_f7.hex_62.Thm_Formalism_MainNotions_DIV_square_hypotheses_of_leaves
import Theorems.hex_b1.hex_65.Thm_Formalism_MainNotions_J_family_auxiliary_prime_size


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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution {VF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.Lev (Fm.D x i)}
    {AF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), AmbForm (Fm.D x i) (VF x hx i).S}
    (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.LocV (Fm.D x i) (VF x hx i) (AF x hx i)) (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (A : ProvA)
    (hA : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), (XF x hx i).ar = A) (hAR : ArchimedeanTheoremFiveParts A)
    (hD : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x),
      Formalism.MainNotions.AbsolutelyIrreducibleSpan.DataAt (Fm.D x i) (VF x hx i) (Fm.L x i).sc.b (VF x hx i).kap)
    (hL : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, Formalism.MainNotions.AbsolutelyIrreducibleSpan.adm9 (Fm.D x i) (Fm.L x i) →
      SquareLeaves (Fm.D x i) (Fm.L x i) (Fm.X x i) (XF x hx i) K) :
    Formalism.MainNotions.AbsolutelyIrreducibleSpan.AdmF Fm XF K := by
  obtain ⟨xa, ha⟩ := Formalism.MainNotions.J.family_auxiliary_prime_size Fm
  obtain ⟨xb, hb⟩ := hL
  exact ⟨max xa xb, fun x hx h0 i => square_hypotheses_of_leaves _ _ _ _ K (by rw [hA x hx i]; exact hAR) (hD x hx i)
    (hb x hx (le_trans (le_max_right _ _) h0) i (ha x (le_trans (le_max_left _ _) h0) hx i))⟩
end Formalism.MainNotions.DIV
