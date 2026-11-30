-- Prove2me | solution 1 for Formalism.MainNotions.DIV.CutDivD.pow_val_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:30:53.537241+00:00
-- url     : https://prove2.me/submissions/1ed1b8ff-023a-41e0-956d-4d33395a1064

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
import Definitions.hex_34.hex_2b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_LocalAdditiveCharacterExpansion
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutDivD
open Finset
open Finset
namespace Formalism.MainNotions.DIV.CutDivD
theorem _root_.solution {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (s t : ZMod p) :
    ζ ^ (s + t).val = ζ ^ s.val * ζ ^ t.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (s.val + t.val) p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
end Formalism.MainNotions.DIV.CutDivD
