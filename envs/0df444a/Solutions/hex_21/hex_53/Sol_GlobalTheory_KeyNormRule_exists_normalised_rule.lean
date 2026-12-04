-- Prove2me | solution 1 for GlobalTheory.KeyNormRule.exists_normalised_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:16:03.510685+00:00
-- url     : https://prove2.me/submissions/17c26d96-d44f-48b8-8c29-56acb93749db

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyRuleCharHalfOfCharZero
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminantStatement
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Definitions.hex_cc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedKeyInvariantRuleCharZero
import Theorems.hex_e6.hex_86.Thm_GlobalTheory_KeyNormRule_exists_rule_sq
import Theorems.hex_f0.hex_a2.Thm_GlobalTheory_KeyNormRule_const_rat_unit
import Theorems.hex_bf.hex_88.Thm_GlobalTheory_KeyNormRule_rule_div
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_12.hex_14.Thm_GlobalTheory_KeyConst_exists_const
import Theorems.hex_a6.hex_26.Thm_GlobalTheory_KeyGalDesc_exists_kaRuleK
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyNormRule
namespace GlobalTheory.KeyNormRule
theorem _root_.solution : Out.Laws → ThetaUnifAV → Key.Chi.InversionStatement → Key.PhHoloStatement → GlobalTheory.TorusAlgebraic → ∀ (g c M : ℕ), 1 ≤ g → KaRule (2 * g) c M → ∃ κ, KaRuleK g (2 * c) M κ ∧ ∀ (x : KeyIn ℂ) (τ Mx : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c₀ : ℂ), x.P.g = g → charHalf x.P.g a b → c₀ ≠ 0 → Mx.det ≠ 0 → NormalAt x τ Mx a b c₀ → (κ ℂ x : ℂ) = (Mx.det ^ 4 / c₀ ^ 8) ^ (2 * c) := by
  intro hL hT hinv hP hA g c M hg hR
  obtain ⟨ka, hka⟩ := GlobalTheory.KeyGalDesc.exists_kaRuleK hL.polBaseChange _ _ _ hR
  obtain ⟨a₀, ha⟩ := GlobalTheory.KeyConst.exists_const hT hinv hP hA _ c M ka (by omega) hka
  obtain ⟨kb, hkb, hv⟩ := exists_rule_sq hinv hka ha
  obtain ⟨r, hr, rfl, h₃⟩ := const_rat_unit hT hg hkb hv (WeierstrassCurve.ofJ0 ℤ)
    (by rw [WeierstrassCurve.ofJ0_Δ]; norm_num)
  obtain ⟨r', -, e, h₂⟩ := const_rat_unit hT hg hkb hv (WeierstrassCurve.ofJ1728 ℤ)
    (by rw [WeierstrassCurve.ofJ1728_Δ]; norm_num)
  obtain rfl : r' = r := Rat.cast_injective e
  obtain ⟨κ, hκ, hκv⟩ := rule_div hkb hr hv fun R K _ _ _ _ _ _ _ hM => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (3 : R) with h | h
    · refine h₃ R K hM ?_
      rw [WeierstrassCurve.ofJ0_Δ]
      convert (h.pow 3).neg using 1
      norm_num
    · refine h₂ R K hM ?_
      rw [WeierstrassCurve.ofJ1728_Δ]
      convert (h.pow 6).neg using 1
      norm_num
  exact ⟨κ, hκ, fun x τ Mx a b c₀ h₁ h₂ h₃ h₄ h₅ => by
    rw [hκv x τ Mx a b c₀ h₁ h₂ h₃ h₄ h₅, _root_.one_mul]⟩
end GlobalTheory.KeyNormRule
