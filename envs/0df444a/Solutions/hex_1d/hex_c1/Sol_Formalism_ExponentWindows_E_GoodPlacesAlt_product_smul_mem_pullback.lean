-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.product_smul_mem_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:38.041538+00:00
-- url     : https://prove2.me/submissions/1e38454a-99d8-49f9-b72a-a36907789fd2

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_44.hex_05.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_pullback_smul_mem_next
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {c : ZMod n} {ell : ℕ} {hh : ℕ → ℕ}
    (h : ∀ s < ell, L.FrobeniusCobounded (c - (s : ZMod n)) (hh s)) (k : ℕ) (hk : k ≤ ell) {x : V}
    (hx : x ∈ L.N c) :
    (∏ s ∈ Finset.range k, B.p s ^ hh s) • x ∈ L.pull (c - (k : ZMod n)) k := by
  induction k with
  | zero =>
    have : x ∈ L.N (c - ((0 : ℕ) : ZMod n)) := by simpa using hx
    simpa [Lat.phiIt] using phiIt_mem_pull L 0 this
  | succ k ih =>
    have e : c - ((k + 1 : ℕ) : ZMod n) + 1 = c - (k : ZMod n) := by
      push_cast
      ring
    have h5 := h k (by omega)
    have ih' := ih (by omega)
    rw [← e] at h5 ih'
    rw [Finset.prod_range_succ, mul_comm, mul_smul]
    exact pullback_smul_mem_next L _ k _ h5 ih'
end Formalism.ExponentWindows.E.GoodPlacesAlt
