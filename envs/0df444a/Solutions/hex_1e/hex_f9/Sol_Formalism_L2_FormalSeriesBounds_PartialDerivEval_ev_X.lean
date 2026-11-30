-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:53:22.100053+00:00
-- url     : https://prove2.me/submissions/55d41388-cffd-4170-b69e-336fef23b175

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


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
theorem _root_.solution (ha : Z0 a) (k : Fin m) (i : Fin d) : ev a (X (k, i) : PS R m d) = a k i := by
  unfold ev; rw [subst_X (hasSubst_ev ha)]
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
