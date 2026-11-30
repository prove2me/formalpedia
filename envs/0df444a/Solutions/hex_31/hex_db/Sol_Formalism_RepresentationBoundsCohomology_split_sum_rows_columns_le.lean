-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.split_sum_rows_columns_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:47:34.052146+00:00
-- url     : https://prove2.me/submissions/5879fb01-d77d-4eff-8d35-5bda23503240

import Definitions.hex_4a.hex_bd.Def_Formalism_WachLatticeTwists_StatementSplit
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_04.hex_1a.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_TheoremFiveSplitOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology
namespace Formalism.RepresentationBoundsCohomology
theorem _root_.solution (v : ℕ∞) (what₂ cols : Finset ℕ) (conj : ℕ → ℕ) (lenRow F G : ℕ → ℕ∞)
    (s R1 R2 R3 R4 R5 R6 : ℕ∞)
    (hk : v ≤ ∑ w ∈ what₂, lenRow w + ∑ w ∈ cols, F w + s + R1 + R2 + R3 + R4 + R5 + R6)
    (hrows : what₂ = cols.image conj) (hF : ∀ w ∈ cols, F w + lenRow (conj w) ≤ G w) :
    v ≤ ∑ w ∈ cols, G w + s + R1 + R2 + R3 + R4 + R5 + R6 := by
  refine hk.trans ?_
  have h1 : ∑ w ∈ what₂, lenRow w ≤ ∑ w ∈ cols, lenRow (conj w) := by
    rw [hrows]
    exact Finset.sum_image_le_of_nonneg (fun _ _ => bot_le)
  have h2 : ∑ w ∈ what₂, lenRow w + ∑ w ∈ cols, F w ≤ ∑ w ∈ cols, G w := by
    calc ∑ w ∈ what₂, lenRow w + ∑ w ∈ cols, F w
        ≤ ∑ w ∈ cols, lenRow (conj w) + ∑ w ∈ cols, F w := add_le_add h1 le_rfl
      _ = ∑ w ∈ cols, (F w + lenRow (conj w)) := by rw [Finset.sum_add_distrib, add_comm]
      _ ≤ ∑ w ∈ cols, G w := Finset.sum_le_sum hF
  gcongr
end Formalism.RepresentationBoundsCohomology
