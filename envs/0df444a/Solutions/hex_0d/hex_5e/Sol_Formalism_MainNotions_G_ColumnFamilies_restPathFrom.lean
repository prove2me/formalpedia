-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restPathFrom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:05.064287+00:00
-- url     : https://prove2.me/submissions/d1b6cc74-62b1-4549-b10d-f0747fe30147

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Theorems.hex_b3.hex_db.Thm_Formalism_MainNotions_G_ColumnFamilies_hstrip_iff
import Theorems.hex_bd.hex_1f.Thm_Formalism_MainNotions_G_ColumnFamilies_isV_of_lt
import Theorems.hex_d8.hex_da.Thm_Formalism_MainNotions_G_ColumnFamilies_Bn_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestPathFrom := by
  intro n N LL B μ hμ
  obtain ⟨h0, hd, hs⟩ := hμ
  refine ⟨⟨res N μ, ?_, ?_, ?_⟩, rfl⟩
  · exact h0
  · intro i
    exact hd i.val (Nat.le_of_lt_succ i.2)
  · intro i
    have h := hs i.val i.2
    rw [isV_of_lt LL i.2, Bn_of_lt B i.2] at h
    have e1 : res N μ i.castSucc = μ i.val := rfl
    have e2 : res N μ i.succ = μ (i.val + 1) := rfl
    rw [e1, e2]
    have e3 : (⟨i.val, i.2⟩ : Fin N) = i := rfl
    rw [e3] at h
    split_ifs at h ⊢ with hv
    · exact (hstrip_iff _ _ _).1 h
    · exact (hstrip_iff _ _ _).1 h
end Formalism.MainNotions.G.ColumnFamilies
