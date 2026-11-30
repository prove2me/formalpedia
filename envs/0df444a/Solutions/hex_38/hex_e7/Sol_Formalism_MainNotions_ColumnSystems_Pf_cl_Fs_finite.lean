-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cl_Fs_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:10.097143+00:00
-- url     : https://prove2.me/submissions/f3eb3db0-ef2b-4e85-bb3f-83975922e930

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_27.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Gt_nonneg
import Theorems.hex_33.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_Gt_support_finite
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono
import Theorems.hex_89.hex_f8.Thm_Formalism_MainNotions_ColumnSystems_Pf_finsum_le_of_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hCD : ChainDimAt)
    (hMU : MatchUpAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (X : Loc) [NeZero X.m] (hD : D1num X)
    (hI : HIext C0 CYb Cde Ck CD Cb X) (hc : CBound Cc X) (j : Fin (numSeg X.TT)) (m : ℝ) (hm : 0 ≤ m)
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry)) :
    (Function.support (Fs C0 CE1 CE2 X j m rz ry)).Finite := by
  classical
  obtain ⟨Φ, hinj, hΦ⟩ := hMU X hD hI hc j m hm rz ry hd
  have hsupp : ∀ z, z ∈ Function.support (Fs C0 CE1 CE2 X j m rz ry) → SrcOK C0 CE1 CE2 X j m rz ry z := by
    intro z hz
    by_contra hn
    apply hz
    unfold Fs
    rw [if_neg hn]
  exact (finsum_le_of_inj (Fs C0 CE1 CE2 X j m rz ry)
    (Gt (r := X.m) (mmLetters C0 CE1 CE2 X j rz ry) (X.seg C0 CE1 CE2 j).bPlus) Φ
    (Gt_nonneg _ _) (Gt_support_finite hCD _ _) (hinj.mono hsupp) (by
      intro z hz
      have hz' := hsupp z hz
      obtain ⟨h1, h2, h3, h4⟩ := hΦ z hz'
      have hjp : z.2.1.2 ≤ (X.seg C0 CE1 CE2 j).bPlus := le_trans hz'.2.1.2 (min_le_right _ _)
      unfold Fs Gt
      rw [if_pos hz', if_pos ⟨h1, h2, by rw [h4]; exact hjp⟩, h3, h4])).1
end Formalism.MainNotions.ColumnSystems.Pf
