-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.Efun_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:23.839932+00:00
-- url     : https://prove2.me/submissions/f53db64c-7cc5-41bb-94a7-7a89fba7ed61

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_f1.hex_b1.Thm_Formalism_ExponentWindows_E_S1_back_spec
import Theorems.hex_aa.hex_44.Thm_Formalism_ExponentWindows_E_S1_Efun_idx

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
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (P : ZMod n → V → Prop) (h0 : ∀ c ∈ Cu.cuts, P (c + j) (R c))
    (hs : ∀ i v, P (i - 1) v → P i (L.φ i v)) (i : ZMod n) : P i (Efun Cu L j R i) := by
  have gen : ∀ (k : ℕ) (a a' : ZMod n) (v : V), a' = a + (k : ZMod n) → P a v →
      P a' (L.phiIt a k v) := by
    intro k
    induction k with
    | zero => intro a a' v h hv; subst h; simpa [Lat.phiIt] using hv
    | succ k ih =>
      intro a a' v h hv
      subst h
      rw [phiIt_succ]
      apply hs
      apply ih a _ v _ hv
      push_cast; ring
  exact gen _ _ _ _ (Efun_idx Cu j i) (h0 _ (back_spec Cu _))
end Formalism.ExponentWindows.E.S1
