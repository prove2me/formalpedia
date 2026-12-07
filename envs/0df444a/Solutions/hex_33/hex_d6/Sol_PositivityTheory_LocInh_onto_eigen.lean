-- Prove2me | solution 1 for PositivityTheory.LocInh.onto_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:36:48.668933+00:00
-- url     : https://prove2.me/submissions/3f41e272-feb4-4349-8793-b5418e4824c9

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
namespace PositivityTheory.LocInh
theorem _root_.solution {A C : Type} [CommRing A] [CommRing C] {k : A →+* C}
    (hk : Function.Injective k) {G : C →+* C} {g : A →+* A} (hG : ∀ x, G (k x) = k (g x))
    {p m n : ℕ} {a : A} {y : C} (ha : k a = k (p : A) ^ m * y) (hy : G y = (p : C) ^ n * y) :
    g a = (p : A) ^ n * a := by
  apply hk
  rw [← hG, map_mul, map_pow, ha, map_mul, map_pow, map_natCast, map_natCast, hy]
  ring
end PositivityTheory.LocInh
