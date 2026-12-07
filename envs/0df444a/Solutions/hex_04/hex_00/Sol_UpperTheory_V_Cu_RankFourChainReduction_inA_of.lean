-- Prove2me | solution 1 for UpperTheory.V.Cu.RankFourChainReduction.inA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:45.3241+00:00
-- url     : https://prove2.me/submissions/fa2911d7-cf80-49e4-9f3c-d463dc690b0d

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_63.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_GysinAl
import Definitions.hex_85.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_GysinPs
import Definitions.hex_9e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_DiesEx
import Definitions.hex_f6.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RestrT
import Definitions.hex_35.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_OverFacts
import Definitions.hex_28.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_FlagFacts
import Definitions.hex_1f.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AffSmulOne
import Definitions.hex_fb.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_GlobalTheory
import Definitions.hex_ad.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_PowOneInj
import Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ContResQ
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Definitions.hex_dc.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsResidualRepRestrictionOfLatticeShape
import Definitions.hex_20.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PChainIV
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_1a.hex_fd.Thm_UpperTheory_V_Ws_Cg_symm
import Theorems.hex_41.hex_c6.Thm_UpperTheory_V_Ws_Cg_trans
import Theorems.hex_66.hex_c9.Thm_UpperTheory_V_Ws_Chn_al_zero
import Theorems.hex_32.hex_97.Thm_UpperTheory_V_Ws_Chn_qM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourChainReduction
open UpperTheory.V.Ws.Chn
namespace UpperTheory.V.Cu.RankFourChainReduction
theorem _root_.solution {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] {Φ : Fr O Γ} {a : O →+* k}
    {P P' : PD Φ.ι Γ k} (h : Φ.IsRes a P) (hq : Supp qQ P.r) (e : P.SameAl P') (h' : InA P') : InA P := by
  have r10 : ∀ g, P.r g 1 0 = 0 := fun g => (e.1 g).trans (h'.1 g 1 0 (by decide) (by decide))
  refine ⟨fun g i j hij hw => ?_, fun v => (e.2 v).symm ▸ h'.2 v⟩
  have : wt i j ∉ qQ ∨ i = 1 ∧ j = 0 ∨ i = 3 ∧ j = 2 := by revert hw; revert i j; decide
  rcases this with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hq g i j hij h1
  · exact r10 g
  · exact al_zero h (qM hq) (r10 g)
end UpperTheory.V.Cu.RankFourChainReduction
