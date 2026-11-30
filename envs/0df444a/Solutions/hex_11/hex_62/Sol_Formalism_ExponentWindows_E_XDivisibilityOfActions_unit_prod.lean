-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.unit_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:51:33.609319+00:00
-- url     : https://prove2.me/submissions/898faf26-2c8c-4bec-b1cb-bdbf2f705beb

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_5e.hex_67.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_unit_pow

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (hU : S.UnitsAt) {s : ℕ} (hs : s < ell) (g : ℕ) (T : Finset ℕ)
    (hT : ∀ s' ∈ T, s' < ell ∧ s' ≠ s) {e : S.Lv}
    (he : (∏ s' ∈ T, B.p s' ^ g) • e ∈ S.Nl s) : e ∈ S.Nl s := by
  classical
  induction T using Finset.induction_on generalizing e with
  | empty => simpa using he
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, mul_comm, mul_smul] at he
    have h1 := ih (fun s' hs' => hT s' (Finset.mem_insert_of_mem hs')) he
    obtain ⟨h2, h3⟩ := hT a (Finset.mem_insert_self _ _)
    exact unit_pow S ((hU s hs).2 a h2 h3) g h1
end Formalism.ExponentWindows.E.XDivisibilityOfActions
