-- Prove2me | solution 1 for PositivityTheory.LocInh.reg_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:00.483619+00:00
-- url     : https://prove2.me/submissions/fd04dbea-a324-47b5-a3fe-efd3c821d5e7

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
theorem _root_.solution {B C E : Type} [CommRing B] [CommRing C] [Field E] {i : B →+* E} {j : C →+* E}
    (hi : Function.Injective i) (h : ∀ c, ∃ b, i b = j c) {b : B} {c : C} (e : j c = i b)
    (hc : IsUnit c) : IsUnit b := by
  obtain ⟨c', hc'⟩ := hc.exists_right_inv
  obtain ⟨b', hb'⟩ := h c'
  refine IsUnit.of_mul_eq_one b' (hi ?_)
  rw [map_mul, ← e, hb', ← map_mul, hc', map_one, map_one]
end PositivityTheory.LocInh
