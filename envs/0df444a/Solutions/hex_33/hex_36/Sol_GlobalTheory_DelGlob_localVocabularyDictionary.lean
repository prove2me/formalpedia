-- Prove2me | solution 1 for GlobalTheory.DelGlob.localVocabularyDictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:31.035462+00:00
-- url     : https://prove2.me/submissions/4564374c-9059-4437-8d9e-97c0f3608d02

import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Theorems.hex_a8.hex_a3.Thm_GlobalTheory_DelGlob_LocalDict_ord_eq_ord
import Theorems.hex_7f.hex_d9.Thm_GlobalTheory_DelGlob_LocalDict_isUnram_iff
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_DelGlob_LocalDict_quasiCharConductor_eq_of_hasExponent
import Theorems.hex_74.hex_01.Thm_GlobalTheory_DelGlob_LocalDict_addCharConductor_eq_of_hasConductor
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelGlob
namespace GlobalTheory.DelGlob
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F], resCard F = GroundTheory.LocalField.residueCard F ∧ (∀ x : Fˣ, ord F x = GroundTheory.LocalField.ord (x : F)) ∧ (∀ χ : Fˣ →* ℂˣ, IsUnram χ ↔ GroundTheory.LocalField.IsUnramifiedChar χ) ∧ (∀ (χ : Fˣ →* ℂˣ) (a : ℕ), HasExponent χ a → GroundTheory.LocalField.quasiCharConductor χ = a) ∧ ∀ (ψ : AddChar F Circle) (c : Fˣ), HasConductor ψ c → GroundTheory.LocalField.addCharConductor ψ = ord F c := by
  intro F _ _ _ _
  exact ⟨rfl, fun x => LocalDict.ord_eq_ord x, fun χ => LocalDict.isUnram_iff χ,
    fun χ a h => LocalDict.quasiCharConductor_eq_of_hasExponent χ a h,
    fun ψ c h => LocalDict.addCharConductor_eq_of_hasConductor ψ c h⟩
end GlobalTheory.DelGlob
