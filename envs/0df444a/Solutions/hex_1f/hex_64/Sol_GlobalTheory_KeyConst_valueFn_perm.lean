-- Prove2me | solution 1 for GlobalTheory.KeyConst.valueFn_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:56:37.498133+00:00
-- url     : https://prove2.me/submissions/8246afc6-c2bd-49a1-834c-c6bc2b8b4d9f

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
import Theorems.hex_df.hex_41.Thm_GlobalTheory_KeyConst_value_spAct
import Theorems.hex_4f.hex_dd.Thm_GlobalTheory_KeyConst_charHalf_bits
import Theorems.hex_64.hex_65.Thm_GlobalTheory_KeyOfPeriod_exists_keyIn_normalAt
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_KeyPow_chiAt_iff_thetaLaw
import Theorems.hex_17.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_chi_of
import Theorems.hex_1f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_spGen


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
theorem _root_.solution (hT : ThetaUnifAV) (hI : Key.Chi.InversionStatement) (hA : GlobalTheory.TorusAlgebraic)
    {g c N : ℕ} {ka : ∀ (K : Type) [Field K] [CharZero K], KeyIn K → Kˣ} (hg : 1 ≤ g) (hk : KaRuleK g c N ka)
    (U : Bits g × Bits g → Matrix (Fin g) (Fin g) ℂ → ℂ) (hU : ∀ p, IsValueFn (ka ℂ) p.1.1 p.2.1 (U p)) :
    ∀ sp ∈ Matrix.symplecticGroup (Fin g) ℤ, ∀ i, ∃ j,
      ∀ τ ∈ ReciprocityTheory.PTheta.SiegelH (Fin g), U i τ = U j (Key.Chi.spAct sp τ) := by
  intro sp hsp i
  obtain ⟨k, k', hk₁, hk₂, hL⟩ :=
    (chiAt_iff_thetaLaw g sp).1 (Key.Chi.chi_of hI Key.Chi.spGen g sp hsp) i.1.1 i.2.1
  refine ⟨(⟨k, hk₁⟩, ⟨k', hk₂⟩), fun τ hτ => ?_⟩
  obtain ⟨x, h, hx⟩ := GlobalTheory.KeyOfPeriod.exists_keyIn_normalAt hT hA g τ _ _ hg hτ.1 hτ.2 (charHalf_bits i.1 i.2)
  exact value_spAct hk i.1.1 i.2.1 k k' _ _ (hU i) (hU (⟨k, hk₁⟩, ⟨k', hk₂⟩)) sp hsp hL τ x h hx
end GlobalTheory.KeyConst
