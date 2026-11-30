-- Prove2me | solution 1 for GlobalTheory.ZH.WeightBundle.sum_pow_neg_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:33.360597+00:00
-- url     : https://prove2.me/submissions/d905fdf2-d1a0-41c7-89bd-33d612f005e1

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle
namespace GlobalTheory.ZH.WeightBundle
theorem _root_.solution {o G : Type} [CommRing o] [IsDomain o] [AddCommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    {w : o} (hw : IsPrimitiveRoot w N) (f : G →+ ZMod N) :
    ∑ a, w ^ (-(f a)).val = if f = 0 then (Fintype.card G : o) else 0 := by
  split_ifs with hf
  · simp [hf]
  · have h := AddChar.sum_eq_zero_of_ne_one
      (ψ := (AddChar.zmodChar N hw.pow_eq_one).compAddMonoidHom (-f)) (by
        intro h
        refine hf (AddMonoidHom.ext fun a => ?_)
        have h1 := DFunLike.congr_fun h a
        rw [AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply, AddChar.one_apply,
          hw.pow_eq_one_iff_dvd] at h1
        have h2 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
        simpa using h2)
    simpa [AddChar.zmodChar_apply] using h
end GlobalTheory.ZH.WeightBundle
