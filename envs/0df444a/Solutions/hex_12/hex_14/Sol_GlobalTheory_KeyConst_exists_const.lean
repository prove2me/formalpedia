-- Prove2me | solution 1 for GlobalTheory.KeyConst.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:07:11.277133+00:00
-- url     : https://prove2.me/submissions/50567d6b-eaf5-4d6d-83ee-371ac8e457f9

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
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_0e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ProdCompEqOfFiniteFamily
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRescale
import Theorems.hex_e7.hex_2e.Thm_GlobalTheory_KeyConst_exists_valueFn
import Theorems.hex_1f.hex_64.Thm_GlobalTheory_KeyConst_valueFn_perm
import Theorems.hex_69.hex_cb.Thm_GlobalTheory_KeyConst_value_zero
import Theorems.hex_4b.hex_7b.Thm_GlobalTheory_KeyPow_NormalAt_mem_siegelH
import Theorems.hex_06.hex_60.Thm_GlobalTheory_const_of_finite_family_spAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyConst
namespace GlobalTheory.KeyConst
theorem _root_.solution : ThetaUnifAV → Key.Chi.InversionStatement → Key.PhHoloStatement → GlobalTheory.TorusAlgebraic → ∀ (g c M : ℕ) (ka : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ), 2 ≤ g → KaRuleK g c M ka → ∃ a₀ : ℂ, ∀ (x : KeyIn ℂ) (τ Mx : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (c₀ : ℂ), x.P.g = g → c₀ ≠ 0 → Mx.det ≠ 0 → NormalAt x τ Mx 0 0 c₀ → (ka ℂ x : ℂ) = a₀ * (Mx.det ^ 4 / c₀ ^ 8) ^ c := by
  intro hT hI hP hA g c N ka hg hk
  choose U hUh hU using exists_valueFn hk
  obtain ⟨a₀, ha⟩ := GlobalTheory.const_of_finite_family_spAct hP g _ U hg hUh (valueFn_perm hT hI hA (by omega) hk U hU)
    (⟨0, fun _ => Or.inl rfl⟩, ⟨0, fun _ => Or.inl rfl⟩)
  refine ⟨a₀, fun x τ Mx c₀ h hc hM hx => ?_⟩
  subst h
  rw [← ha τ hx.mem_siegelH]
  exact value_zero x hk _ (hU (⟨0, fun _ => Or.inl rfl⟩, ⟨0, fun _ => Or.inl rfl⟩)) τ Mx c₀ hc hM hx
end GlobalTheory.KeyConst
