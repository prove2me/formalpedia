-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.H0_length_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:04:44.819067+00:00
-- url     : https://prove2.me/submissions/f69a97f7-2aea-4e87-b6ea-5117fd104e56

import Definitions.hex_f7.hex_d4.Def_Formalism_WachLatticeTwists_HodgeTateChains_AdicPerturbationFixedFreeAndCoboundary
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_fc.hex_ab.Thm_Formalism_RepresentationBoundsCohomology_submoduleLengthBound_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : InvariantsLengthBound := by
  intro ℓ _ w m hm h2 hw U h0U hne D hP hUn hFl hLES hInv O _ _ _ d _ N φ
  have hk := h0 ℓ w m hm h2 hw U h0U hne D hP hUn hFl hLES hInv
  apply Formalism.RepresentationBoundsCohomology.submoduleLengthBound_statement O d N ℓ (c0 ℓ m U)
  intro x hx
  have h1 : (ℓ ^ c0 ℓ m U) • φ.symm ⟨x, hx⟩ = 0 := by
    have := hk (φ.symm ⟨x, hx⟩)
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
    exact this
  have h3 : (ℓ ^ c0 ℓ m U) • (⟨x, hx⟩ : N) = 0 := by
    have := congrArg φ h1
    rwa [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at this
  have h4 : (ℓ ^ c0 ℓ m U) • x = 0 := congrArg Subtype.val h3
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact h4
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
