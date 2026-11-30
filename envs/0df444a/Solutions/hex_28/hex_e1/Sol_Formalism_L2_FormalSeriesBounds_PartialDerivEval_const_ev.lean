-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.const_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:55:44.694523+00:00
-- url     : https://prove2.me/submissions/8039586e-b17f-4d48-910a-e31884158538

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}
variable {m n : ℕ} {a : Fin m → Pt R n d}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution (ha : Z0 a) {f : PS R m d} (hf : constantCoeff f = 0) : constantCoeff (ev a f) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_ev ha) (fun p => ha p.1 p.2) hf
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
