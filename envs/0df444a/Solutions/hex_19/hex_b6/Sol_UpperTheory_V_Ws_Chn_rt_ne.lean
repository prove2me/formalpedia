-- Prove2me | solution 1 for UpperTheory.V.Ws.Chn.rt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:17:11.945521+00:00
-- url     : https://prove2.me/submissions/904b24d2-f0af-43ea-bf44-7eb110020b59

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_bf.hex_2d.Thm_UpperTheory_V_Ws_Chn_rt_wt
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] {Φ : Fr O Γ} {a : O →+* k}
namespace UpperTheory.V.Ws.Chn
theorem _root_.solution (h : Φ.Ok a) : ∀ w ∈ roots, a (Φ.rt w Φ.g0) ≠ 1 := by
  intro w hw e
  have : ∃ i j, i ≠ j ∧ wt i j = w := by clear e; revert w; decide
  obtain ⟨i, j, hij, rfl⟩ := this
  have h1 := (h.dist i j hij).ne_zero
  rw [← rt_wt h i j, Units.val_mul, map_mul, e, one_mul, sub_self] at h1
  exact h1 rfl
end UpperTheory.V.Ws.Chn
