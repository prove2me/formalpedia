-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.cmap_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:00.712156+00:00
-- url     : https://prove2.me/submissions/70054595-326e-437b-b974-429a166f03f4

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Theorems.hex_23.hex_5c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_coeff_cmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] (f : KK O →+ ℚ_[p])
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {σ : Type} (y : MvPolynomial σ (KK O)) : (cmap f y).support ⊆ y.support := by
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro h0
  apply hm
  rw [coeff_cmap, h0, map_zero]
end Formalism.MainNotions.G.SymmetricFormBlocks
