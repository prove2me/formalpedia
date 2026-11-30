-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.pullback_smul_mem_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:52.696636+00:00
-- url     : https://prove2.me/submissions/1fccac4d-309d-4bd2-8c48-0b184861b331

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_6c.hex_89.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_q
import Theorems.hex_52.hex_24.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_span
import Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow
import Theorems.hex_67.hex_90.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_smul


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
theorem _root_.solution (i : ZMod n) (k h : ℕ) (h5 : L.FrobeniusCobounded (i + 1) h) {y : V}
    (hy : y ∈ L.pull (i + 1) k) : B.p k ^ h • y ∈ L.pull i (k + 1) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have h5' := h5 w hw
    rw [add_sub_cancel_right] at h5'
    have := phiIt_span L i k h5'
    rwa [phiIt_smul, it_pow, it_q] at this
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
end Formalism.ExponentWindows.E.GoodPlacesAlt
