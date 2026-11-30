-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pair_first_weight_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:17:42.744318+00:00
-- url     : https://prove2.me/submissions/a73a91de-7064-4a94-8962-0447b9ac5437

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_5c.hex_c4.Thm_Formalism_MainNotions_ColumnSystems_Pf_pfa_odd_nonneg
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_93.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_wb_last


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
open Formalism.MainNotions.G
variable {s r A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ} {lam : Fin r → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hP : IsPair A Ai Ci mu lam) (hr : 2 * s + 1 ≤ r) [NeZero r] :
    0 ≤ lam ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ ∧ lam ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ ≤ pairC mu s := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  obtain ⟨i1, i2⟩ := hP.2 ⟨0, hr0⟩
  refine ⟨le_trans ?_ i1, ?_⟩
  · have h := pfa_odd_nonneg hP hr s le_rfl
    have e : wbK mu (2 * s + 1) 0 = mu (Fin.last _) (Fin.succ ⟨0, hr0⟩) := wb_last 0 hr0
    rw [e] at h; exact h
  · have e : pairC mu s = mu (Fin.last _) (Fin.castSucc ⟨0, hr0⟩) := by
      unfold pairC; rw [finPos_eq (2 * s + 1) (2 * s + 1) (by omega)]; rfl
    rw [e]; exact i2
end Formalism.MainNotions.ColumnSystems.Pf
