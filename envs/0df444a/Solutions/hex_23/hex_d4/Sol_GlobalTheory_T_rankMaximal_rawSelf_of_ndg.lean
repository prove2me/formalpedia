-- Prove2me | solution 1 for GlobalTheory.T.rankMaximal_rawSelf_of_ndg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:03:21.357773+00:00
-- url     : https://prove2.me/submissions/49e7553c-609a-4931-8865-af98e79a9aa1

import Mathlib
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowConditionTwoSelfConjugateOfNonDegenerate
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_01.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowConditionTwoSelfConjugateOfNonDegenerateStatement
import Theorems.hex_98.hex_53.Thm_GlobalTheory_RowAtSelf_rowCondition_two_selfConjugate_of_nonDegenerate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I0 : Type) [Fintype I0] (p : SelfData Y d I0), NDG Y → ∀ Hc : ∀ g, (Y.rawSelf p).CartHyp V g, RawChart.RankMaximalCondition Hc := by
  first | exact @GlobalTheory.RowAtSelf.rowCondition_two_selfConjugate_of_nonDegenerate | exact GlobalTheory.RowAtSelf.rowCondition_two_selfConjugate_of_nonDegenerate | (intros; apply GlobalTheory.RowAtSelf.rowCondition_two_selfConjugate_of_nonDegenerate <;> assumption)
end _root_.GlobalTheory.T
