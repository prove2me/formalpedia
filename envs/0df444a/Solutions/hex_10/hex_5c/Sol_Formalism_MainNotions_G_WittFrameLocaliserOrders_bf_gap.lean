-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:31.481462+00:00
-- url     : https://prove2.me/submissions/438df0fa-bd4d-44d0-8bf0-8d6c2cb9924f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 6 * r + 1) (he : Even c) {y : ℤ}
    (hy : posOf n' y ∈ TT) (hlt : y < bf_tp TT u b c) : y + u < bf_tp TT u b c := by
  obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
  obtain ⟨⟨lo, hi, _, _⟩, uniq⟩ := bf_tp_spec TT r u h h1 h2 he
  by_contra hcon
  have hcon' : bf_tp TT u b (c0 + 1) ≤ y + u := not_lt.1 hcon
  have ho : Odd c0 := Nat.not_even_iff_odd.1 (Nat.even_add_one.1 he)
  have hc0 : 1 ≤ c0 := ho.pos
  have hcast : ((c0 + 1 : ℕ) : ℤ) * u = (c0 : ℤ) * u + u := by push_cast; ring
  rw [hcast] at lo hi
  by_cases hy2 : y < b + (c0 : ℤ) * u
  · exact (h c0 hc0 (by omega)).1 ho y (by linarith) hy2 hy
  · have := uniq y (by rw [hcast]; linarith) (by rw [hcast]; linarith) hy
    linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
