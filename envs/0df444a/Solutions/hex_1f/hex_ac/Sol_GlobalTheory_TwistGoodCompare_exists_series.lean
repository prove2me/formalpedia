-- Prove2me | solution 1 for GlobalTheory.TwistGoodCompare.exists_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:36:15.246196+00:00
-- url     : https://prove2.me/submissions/32705b54-5ab6-484d-9128-12bfb33fe572

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_TwistGoodCompare_goodPowers_congr
import Theorems.hex_0e.hex_7b.Thm_GlobalTheory_TwistGoodCompare_eq_of_setting_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems (TwDatum Twisted SameBelow SamePair LiesUnder TwistedPlaceSettings namedPrimes expDat GoodDatum GoodSystem
  recorded ExistsChoice WithToricIntegralityConstant FamTwGood TwGoodClosed)
open GlobalTheory GlobalTheory.TwistGoodCompare
variable {D : D7}
namespace GlobalTheory.TwistGoodCompare
theorem _root_.solution {E : IntegralHeckeForms.XD D} {N0} {t : D.what₂.places.Pl → TwDatum D} (h1 : AtPlace t) (h2 : OnePerPair t)
    (h : ∀ w, Twisted D w → ∃ S, GoodPowers ⟨E, N0, S⟩ (t w)) :
    ∃ S, ∀ w, Twisted D w → GoodPowers ⟨E, N0, S⟩ (t w) := by
  have key : ∀ i : D.ntw.Tw, ∃ S, ∀ w, Twisted D w → (t w).1 = i → GoodPowers ⟨E, N0, S⟩ (t w) := by
    intro i
    by_cases hi : ∃ w, Twisted D w ∧ (t w).1 = i
    · obtain ⟨w0, hw0, e0⟩ := hi
      obtain ⟨S, hS⟩ := h w0 hw0
      exact ⟨S, fun w hw e => eq_of_setting_eq h1 h2 hw0 hw (e0.trans e.symm) ▸ hS⟩
    · exact ⟨fun _ _ _ => ∅, fun w hw e => absurd ⟨w, hw, e⟩ hi⟩
  choose S hS using key
  exact ⟨fun i => S i i, fun w hw => goodPowers_congr rfl (hS _ w hw rfl)⟩
end GlobalTheory.TwistGoodCompare
