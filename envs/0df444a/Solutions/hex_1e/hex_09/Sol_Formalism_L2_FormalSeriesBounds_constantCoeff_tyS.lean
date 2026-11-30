-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.constantCoeff_tyS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:34:59.748845+00:00
-- url     : https://prove2.me/submissions/dac0841f-f10b-4f98-bf1d-1c62e9bac87f

import Definitions.hex_d3.hex_1d.Def_Formalism_LocalToGlobal_CharacterGerms_GeOfPowEqOne
import Definitions.hex_8c.hex_b5.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffAlongCvCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) (a : ℕ → C) : PowerSeries.constantCoeff (tyS l a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [tyS, PowerSeries.coeff_mk]
  simp
end Formalism.L2.FormalSeriesBounds
