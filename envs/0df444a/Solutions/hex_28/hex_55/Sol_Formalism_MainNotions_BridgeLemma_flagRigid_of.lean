-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.flagRigid_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:57.950213+00:00
-- url     : https://prove2.me/submissions/4f784fcb-5bbc-4220-aa44-83e10a6f1cf3

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_33.hex_0d.Thm_Formalism_MainNotions_BridgeLemma_r_shape_of_sameFlag
import Theorems.hex_d1.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_r_inS_of_shape_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h1 : RelScal D X) (h2 : ZetaOne D X) (h3 : UnipExt D X) : FlagRigid D X := by
  intro u t hS hrel
  obtain ⟨c, ζ, hsh⟩ := r_shape_of_sameFlag hS
  have hζ : ζ = 1 := h2 u t c ζ hsh
  have hc : ∀ a, c a = 1 := fun a => by rw [h1 u t c ζ hsh hrel a, hζ]
  exact h3 u t (r_inS_of_shape_one hsh hc hζ)
end Formalism.MainNotions.BridgeLemma
