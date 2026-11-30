-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.p_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:13.651451+00:00
-- url     : https://prove2.me/submissions/15910ed5-b446-4045-86ee-8de63e13f3fe

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_3c.hex_d8.Thm_Formalism_ExponentWindows_E_Prim_p_eq
import Theorems.hex_97.hex_f4.Thm_Formalism_ExponentWindows_E_Prim_itAlg_apply
import Theorems.hex_30.hex_54.Thm_Formalism_WachCohomologyFacts_PPs_p_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {B : Base O} (h3 : B.E3) (hℓ : 2 ≤ B.ℓ) {s s' : ℕ} (hs : s < s') :
    ∃ d : PowerSeries O, B.p s' = d * B.p s + C (B.ℓ : O) := by
  obtain ⟨u, hu⟩ := h3
  have hit : ∀ k, (⇑B.φ)^[k + 1] X =
      (⇑B.φ)^[k] (u : PowerSeries O) * (⇑B.φ)^[k] X * (⇑B.φ)^[k] B.q ^ (B.ℓ - 1) := by
    intro k
    rw [Function.iterate_succ_apply, hu, ← itAlg_apply, map_mul, map_mul, map_pow, itAlg_apply,
      itAlg_apply, itAlg_apply]
  have hdiv : ∀ t, s + 1 ≤ t → B.p s ∣ (⇑B.φ)^[t] X := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [hit s]
      exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    | succ t _ ih =>
      rw [hit t]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left ih _) _
  obtain ⟨d, hd⟩ := hdiv s' hs
  refine ⟨d, ?_⟩
  rw [p_eq B s', hd]
  ring
end Formalism.ExponentWindows.E.Prim
