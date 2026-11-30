-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.Ar_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:21:23.894136+00:00
-- url     : https://prove2.me/submissions/d3733412-8c0a-4d8c-a6bb-2f7b73cbb052

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Theorems.hex_58.hex_af.Thm_Formalism_MainNotions_flipOneThree_Pf_filter_lt_one
import Theorems.hex_90.hex_fc.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_abs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (lamO : Fin n' → Fin (m + 1) → ℤ) (c : ℕ) (h : ∀ s i, |lamO s i| ≤ c) :
    Ar 1 lamO - Elast lamO ≤ ((2 * n' * c : ℕ) : ℤ) := by
  unfold Ar Elast
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ s ∈ (Finset.univ : Finset (Fin n')),
      (∑ i : Fin (m + 1) with i.val < 1, lamAt lamO s i) - lamAt lamO s (Fin.last m) ≤ 2 * (c : ℤ) := by
    intro s _
    rw [filter_lt_one, Finset.sum_singleton]
    have h2 := abs_le.1 (lamAt_abs lamO c h s 0)
    have h3 := abs_le.1 (lamAt_abs lamO c h s (Fin.last m))
    linarith [h2.2, h3.1]
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h4
  refine le_trans h4 ?_
  push_cast
  rw [nsmul_eq_mul]
  linarith
end Formalism.MainNotions.flipOneThree.Pf
