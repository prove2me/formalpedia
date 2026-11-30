-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.lattice_exponent_property_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:16.979269+00:00
-- url     : https://prove2.me/submissions/ec9e8851-9d87-487b-b2cf-149c3f2f17e0

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf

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
theorem _root_.solution {i : ZMod n} {m m' : ℕ} (h : L.P5M i m) (hm : m ≤ m') : L.P5M i m' := by
  intro v hv
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, mul_smul]
  exact (L.N i).smul_mem _ (h v hv)
end Formalism.ExponentWindows.E.GoodPlacesAlt
