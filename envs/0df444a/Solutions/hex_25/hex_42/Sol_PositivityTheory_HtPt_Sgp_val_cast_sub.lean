-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.val_cast_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:43:34.68014+00:00
-- url     : https://prove2.me/submissions/23f97afd-3246-4e9c-962f-48220889beb6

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
theorem _root_.solution {p m : ℕ} [NeZero p] [NeZero m] (h : p ∣ m) (z : ZMod m) :
    (z.val : R) - ((ZMod.castHom h (ZMod p) z).val : R) ∈ Ideal.span {(p : R)} := by
  have key : (z.val : R) = ((z.val % p : ℕ) : R) + (p : R) * ((z.val / p : ℕ) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, Ideal.mem_span_singleton]
  refine ⟨((z.val / p : ℕ) : R), ?_⟩
  rw [key]
  ring
end PositivityTheory.HtPt.Sgp
