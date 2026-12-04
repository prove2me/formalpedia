-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.mem_all_filtered_powers_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:13:04.48018+00:00
-- url     : https://prove2.me/submissions/89687756-0180-447b-88e0-6368cdcdfd8a

import Mathlib
import Theorems.hex_7f.hex_1c.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_ideal_smul_submodule_le
import Theorems.hex_48.hex_49.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hausdorff_mem_all_powers_zero
import Theorems.hex_80.hex_82.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_power_series_X_cancel
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm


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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (hC : L.Complete) (hX : L.XReg) (i : ZMod n) (M : ℕ) {v : V}
    (h : ∀ k : ℕ, v ∈ sm (X ^ M) (B.mm ^ k • L.N i)) : v = 0 := by
  obtain ⟨w, hw, rfl⟩ := mem_sm.1 (h 0)
  have hwN : w ∈ L.N i := ideal_smul_submodule_le _ _ hw
  have : IsAdicComplete B.mm (L.N i) := hC i
  have hw0 : w = 0 := by
    apply hausdorff_mem_all_powers_zero B.mm (L.N i)
    intro k
    obtain ⟨w', hw', e⟩ := mem_sm.1 (h k)
    have : w' - w = 0 := by
      apply power_series_X_cancel L hX i M ((L.N i).sub_mem (ideal_smul_submodule_le _ _ hw') hwN)
      rw [smul_sub, e, sub_self]
    rw [← sub_eq_zero.1 this]
    exact hw'
  rw [hw0, smul_zero]
end Formalism.ExponentWindows.E.GoodPlacesAlt
