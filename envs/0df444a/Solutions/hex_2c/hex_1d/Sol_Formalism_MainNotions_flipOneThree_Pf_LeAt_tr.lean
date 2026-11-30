-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.LeAt_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:16.838131+00:00
-- url     : https://prove2.me/submissions/37d16fc8-2791-4b53-a695-d322a97f9c86

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
import Theorems.hex_fa.hex_48.Thm_Formalism_MainNotions_flipOneThree_Pf_img1
import Theorems.hex_06.hex_5e.Thm_Formalism_MainNotions_flipOneThree_Pf_img2
import Theorems.hex_2d.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_mapSub_span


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (s : ℕ) {k : ℕ} (e : Edge R₁.W R₁.Qq k) :
    mapSub I.JO (LeAt p R₁.ι R₁.σ R₁.w s e) =
      LeAt p R₂.ι R₂.σ R₂.w s ⟨mapSub I.JW e.src, mapSub I.JW e.tgt⟩ := by
  unfold LeAt extO
  rw [← Submodule.span_union, mapSub_span, Set.image_union, Submodule.span_union, img1, img2]
end Formalism.MainNotions.flipOneThree.Pf
