-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.dict_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:32:18.788183+00:00
-- url     : https://prove2.me/submissions/5de1db91-d16f-4ee7-afa7-3edc7e3fd9ce

import Definitions.hex_3b.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfParts
import Definitions.hex_fd.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ReflectionMemGlevCastSucc
import Mathlib
import Definitions.hex_bc.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CardFinRange
import Theorems.hex_46.hex_68.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_r_le_segN
import Theorems.hex_24.hex_2f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_dict_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section Dict
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
private theorem segE_le_lemma_8 (J : ℤ) {a b : Fin (segN F J)} : segE F J a ≤ segE F J b ↔ a ≤ b := by
  unfold segE
  rw [Subtype.coe_le_coe]
  exact OrderIso.le_iff_le _
end Dict
end Formalism.MainNotions.SelectionLemmas.Pf.TE
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (F : Frames n' r) (j : ℤ) {L₁ N₁ : ℕ}
variable {F} {j}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hV : F.Valid L₁ N₁) (i : Fin (segN F j)) : F.IsW j (segE F j i) ↔ i.val < r := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hr := r_le_segN hV j
  have hw : segE F j ⟨r - 1, by omega⟩ = F.fr (j - 1) (r - 1) :=
    dict_wE hV _ (by show r - 1 < r; omega)
  unfold Frames.IsW
  rw [← hw, segE_le_lemma_8, Fin.le_iff_val_le_val]
  show i.val ≤ r - 1 ↔ i.val < r
  omega
end Formalism.MainNotions.SelectionLemmas.Pf.TE
