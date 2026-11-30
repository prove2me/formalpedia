-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.Efun_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:01:18.651372+00:00
-- url     : https://prove2.me/submissions/098dd164-b8b1-4aa1-981b-a74290693958

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_89.hex_da.Thm_Formalism_ExponentWindows_E_S1_gam_phiIt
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
theorem _root_.solution (i : ZMod n) :
    L.γ i (Efun Cu L j R i) = Efun Cu L j (fun c => L.γ (c + j) (R c)) i :=
  gam_phiIt L _ i _ (Efun_idx Cu j i) _
end Formalism.ExponentWindows.E.S1
