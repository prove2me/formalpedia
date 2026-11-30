-- Prove2me | solution 1 for GlobalTheory.TwistGoodCompare.eq_of_setting_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:30.254134+00:00
-- url     : https://prove2.me/submissions/19a1fcbe-663f-46b6-b37e-580937893d0b

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
import Theorems.hex_67.hex_4e.Thm_GlobalTheory_TwistGoodCompare_sameBelow_of_liesUnder
import Theorems.hex_87.hex_1e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_samePair_conj
import Theorems.hex_c4.hex_2a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodPairSystems_twisted_conj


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
theorem _root_.solution {t : D.what₂.places.Pl → TwDatum D} (h1 : AtPlace t) (h2 : OnePerPair t)
    {w w' : D.what₂.places.Pl} (hw : Twisted D w) (hw' : Twisted D w') (e : (t w).1 = (t w').1) : t w = t w' := by
  have cw := (GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.twisted_conj w).2 hw
  have cw' := (GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.twisted_conj w').2 hw'
  have ew := h2 _ _ hw cw (GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.samePair_conj w)
  have ew' := h2 _ _ hw' cw' (GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems.samePair_conj w')
  rcases h1 w hw with a | a <;> rcases h1 w' hw' with b | b <;> rw [← e] at b <;>
    have s := sameBelow_of_liesUnder a b
  · exact h2 _ _ hw hw' (Or.inl s)
  · rw [ew']; exact h2 _ _ hw cw' (Or.inl s)
  · rw [ew]; exact h2 _ _ cw hw' (Or.inl s)
  · rw [ew, ew']; exact h2 _ _ cw cw' (Or.inl s)
end GlobalTheory.TwistGoodCompare
