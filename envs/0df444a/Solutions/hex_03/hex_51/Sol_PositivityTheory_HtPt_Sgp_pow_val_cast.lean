-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.pow_val_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:45:26.989508+00:00
-- url     : https://prove2.me/submissions/9bf4aee0-50b0-47f5-82c5-fd86b052dcc2

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {U : Type} [Monoid U] {p m : ℕ} [NeZero p] [NeZero m] (h : p ∣ m) {ζ : U} (hζ : ζ ^ p = 1)
    (z : ZMod m) : ζ ^ (ZMod.castHom h (ZMod p) z).val = ζ ^ z.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div z.val p, pow_add, pow_mul, hζ, one_pow, mul_one]
end PositivityTheory.HtPt.Sgp
