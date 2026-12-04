-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.edef_of_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:13.948655+00:00
-- url     : https://prove2.me/submissions/ac9dd1f7-2fa0-4759-bfbc-8cd57bfbab98

import Definitions.hex_09.hex_a2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmLed
import Definitions.hex_93.hex_8f.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmErr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
variable {D : D7} {sc : Scale} {aT bT : D.host.TT → ℤ} {η Cc Ct CGam : ℝ} {j0 : ℕ}
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h : LedHyp D sc aT bT η Cc Ct CGam j0) (Nu : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V)
    (S1 : Finset D.what₂.places.Pl) (X : ErrX D) (K : G.Consts) (c : ErrC) (L : SizeData₂ D) (h1 : L.sc = (baseE h Nu S1 X K c).sc)
    (h2 : L.etaSz = (baseE h Nu S1 X K c).etaSz) (h3 : L.Sc = (baseE h Nu S1 X K c).Sc)
    (h4 : L.E = (baseE h Nu S1 X K c).E) : L.EDef X K c := by
  intro u j _ w
  rw [h4]
  show Eval (baseZ h Nu) X K c u j w = Eval L X K c u j w
  unfold Eval EatG EatC EatI EatX
  rw [h1, h2, h3]
  rfl
end Formalism.MainNotions.Inhab
