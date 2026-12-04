-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.natCast_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:52.548678+00:00
-- url     : https://prove2.me/submissions/ea741915-6301-4242-8403-68402071a29c

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (p : Ideal (𝓞 E)) (T : ℕ) (hT : T.Prime) (hN : Ideal.absNorm p = T) (x : 𝓞 E) :
    ∃ n : ℕ, x - (n : 𝓞 E) ∈ p := by
  have hc : Nat.card (𝓞 E ⧸ p) = T := by rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hN]
  have : Finite (𝓞 E ⧸ p) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hT.ne_zero)
  let _ := Fintype.ofFinite (𝓞 E ⧸ p)
  have : NeZero T := ⟨hT.ne_zero⟩
  have hc' : Fintype.card (𝓞 E ⧸ p) = T := by rw [Fintype.card_eq_nat_card, hc]
  let e := ZMod.ringEquivOfPrime (𝓞 E ⧸ p) hT hc'
  obtain ⟨k, hk⟩ := e.surjective (Ideal.Quotient.mk p x)
  refine ⟨k.val, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, ← hk, ← map_natCast e k.val,
    ZMod.natCast_zmod_val, sub_self]
end Formalism.MainNotions.BridgeRowsGenus
