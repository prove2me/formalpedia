-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:53:24.208055+00:00
-- url     : https://prove2.me/submissions/63f54e4b-a97a-49b4-8823-2b6abfa54b0a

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
theorem _root_.solution {l : ℕ} {b : Fin l → Pt R m d} (hb : Z0 b) (ha : Z0 a) (f : PS R l d) :
    ev a (ev b f) = ev (fun k i => ev a (b k i)) f := by
  unfold ev; rw [subst_comp_subst_apply (hasSubst_ev hb) (hasSubst_ev ha)]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
