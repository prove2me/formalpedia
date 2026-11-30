-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.strip_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:42:57.58987+00:00
-- url     : https://prove2.me/submissions/a25c6f32-ec7e-40d8-b617-80547f7b6627

import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows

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
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [NeZero r] {nu mu : Fin r → ℤ} {g : ℕ} (h : Strip nu mu g) : nu 0 ≤ mu 0 + g := by
  obtain ⟨h1, -, h3⟩ := h
  have hs : ∑ i, (nu i - mu i) = g := by
    rw [Finset.sum_sub_distrib]
    exact h3
  have h0 := Finset.single_le_sum (f := fun i => nu i - mu i) (fun i _ => sub_nonneg.mpr (h1 i))
    (Finset.mem_univ (0 : Fin r))
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
